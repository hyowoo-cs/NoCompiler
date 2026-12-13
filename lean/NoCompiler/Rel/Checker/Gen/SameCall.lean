import NoCompiler.Rel.Checker.Gen.Sound

/-!
# Calls of an unchanged function on both sides (`Cert.same`)

Both functions call the same callee `e` (listed in `Cert.same`), whose code neither side's
replacement changes. Here a call is one machine step from the callee's entry (`SameCalls`): it
returns to the caller's return address, with the registers other than `ra` and the memory a
function of the registers other than `ra` and the memory at the entry. The checker does not
execute the callee:

* an explored path ends at a listed entry (as at an exit);
* two path ends at the same listed entry pair (`callPair`) when every register but `ra` and the
  memory are equal on both sides, the return addresses are literals `rL`, `rR`, and the
  certificate has a *call cut* at `(rL, rR)` (`callCut`): every register but `ra` the shared
  variable `32 + r`, the common memory, no facts and no stack slots. After the two calls the
  states agree on those registers and the memory, so the call cut holds of them, and the cut's
  own segment is checked as every cut's is. The flags and further state are unknown after it.

`checkWithC_sound`: the conclusion of `checkWith_sound` for a machine whose calls of the listed
entries are such steps (`SameCalls`). For a concrete instruction set it is instantiated with a
machine whose step at a listed entry is an arbitrary transformer of that kind
(AArch64: ISA/AArch64/Rel/SameCall.lean); that the real callee's run is such a transformer is a
hypothesis of the deployment, not a fact the checker shows.
-/
namespace NoCompiler.Rel.Gen

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)

/-- The variables and memory variables of `t` are below `b`. -/
def below (b : Nat) : Tm → Bool
  | .var i => decide (i < b)
  | .mvar j => decide (j < b)
  | .hv .. | .lit _ | .blit _ => true
  | .rop _ x y | .rwop _ x y | .br _ x y | .ld _ x y => below b x && below b y
  | .uop _ x | .sh _ x _ | .shw _ x _ | .b2w x | .bnot x => below b x
  | .uf _ x y z | .ite x y z | .st _ x y z => below b x && below b y && below b z

/-- A bound on `t`'s variables and memory variables (checked with `below`). -/
def bnd : Tm → Nat
  | .var i | .mvar i => i + 1
  | .hv .. | .lit _ | .blit _ => 0
  | .rop _ x y | .rwop _ x y | .br _ x y | .ld _ x y => max (bnd x) (bnd y)
  | .uop _ x | .sh _ x _ | .shw _ x _ | .b2w x | .bnot x => bnd x
  | .uf _ x y z | .ite x y z | .st _ x y z => max (bnd x) (max (bnd y) (bnd z))

/-- The memory after a call: the caller's `n` frame words from `sp` (as the memory `m` before the
    call has them, normalised: a load resolves through a store to the stored term as it is) over
    the unknown memory `mvar mf`. -/
def frameMem (sp m : Tm) (mf : Nat) : Nat → Tm
  | 0 => .mvar mf
  | n + 1 => .st 8 (frameMem sp m mf n) (.rop .add sp (.lit (BitVec.ofNat 64 (8 * n))))
      (norm (.ld .ld m (.rop .add sp (.lit (BitVec.ofNat 64 (8 * n))))))

/-- The frame size of the named call site returning to `p` (`Cert.frames`). -/
def frameOf (X : Cert) (p : Word) : Option Nat := (X.frames.find? (·.1 == p)).map (·.2)

/-- A side after a call returning to `p`, with the fresh variables from `b`: at a named call site
    (`K` some) the callee-saved registers `keep` and the frame words as before the call; the other
    registers but `ra` the shared variables `b + 2r`; `ra` and the further slots (flags, vector
    registers) the side's own `b + 2r + side`; the rest of the memory the variable `mvar b`. -/
def afterCall (keep : List Reg) (ra sp : Nat) (σ : Side) (side b : Nat) (p : Word)
    (K : Option Nat) : Side :=
  { pc := some p
    regs := fun r =>
      if r < 32 ∧ K.isSome = true ∧ keep.any (·.val == r) = true then σ.regs r
      else if r < 32 ∧ r ≠ ra then .var (b + 2 * r) else .var (b + 2 * r + side)
    mem := frameMem (σ.regs sp) σ.mem b ((K.getD 0) / 8) }

/-- The terms the sides keep across a call. -/
def callTerms (keep : List Reg) (sp : Nat) (σL σR : Side) (P : Path) : List Tm :=
  σL.regs sp :: σR.regs sp :: σL.mem :: σR.mem ::
    (keep.map (fun r => σL.regs r.val) ++ keep.map (fun r => σR.regs r.val) ++ P.map (·.1))

/-- The first fresh variable after a call. -/
def callBound (keep : List Reg) (sp : Nat) (σL σR : Side) (P : Path) : Nat :=
  32 + ((callTerms keep sp σL σR P).map bnd).foldr max 0

/-- Two path ends at the same listed callee entry, with equal registers (but `ra`) and memory
    and literal return addresses: the two sides after the calls. -/
def callNext (keep : List Reg) (X : Cert) (σL σR : Side) (P : Path) : Option (Side × Side) :=
  match σL.pc, σR.pc, get σL I.ra, get σR I.ra with
  | some pL, some pR, .lit rL, .lit rR =>
    if pL == pR && X.same.contains pL && X.entryMemR == 0 &&
        (List.range 32).all (fun r => r == I.ra || eqUnder dec 4 P (get σL r) (get σR r)) &&
        memEq I (eqUnder dec 4 P) none σL.mem σR.mem &&
        (callTerms keep I.sp σL σR P).all (below (callBound keep I.sp σL σR P)) &&
        decide ((frameOf X rL).getD 0 < 2 ^ 32) && decide ((frameOf X rR).getD 0 < 2 ^ 32) then
      some (afterCall keep I.ra I.sp σL 0 (callBound keep I.sp σL σR P) rL (frameOf X rL),
        afterCall keep I.ra I.sp σR 1 (callBound keep I.sp σL σR P) rR (frameOf X rR))
    else none
  | _, _, _, _ => none

/-- A side's exploration stops at the listed callee entries too. -/
def cfgC {Img DomT : Type} (K : Cfg Img DomT) (X : Cert) : Cfg Img DomT :=
  { K with exits := K.exits ++ X.same }

/-- How many calls in a row a segment continues after. -/
def callDepth : Nat := 16

/-- One segment, as `checkSegWith` with the default checks; two ends at a call continue after it
    (at most `d` calls in a row). -/
def checkSegC (keep : List Reg) (X : Cert) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) :
    Nat → Bool → Bool → List (Nat × Tm) → Side → Side → Path → Bool
  | d, stL, stR, cr, σL, σR, P =>
  match sideRun I (cfgC (cfgL I dec X cL DL) X) X.fuel stL σL P with
  | none => false
  | some outsL => outsL.all fun oL =>
    match sideRun I (cfgC (cfgR I dec X cR DR) X) X.fuel stR σR oL.2 with
    | none => false
    | some outsR => outsR.all fun oR =>
      (match callNext I dec keep X oL.1 oR.1 oR.2 with
       | some (σL', σR') =>
         (match d with
          | d' + 1 => checkSegC keep X cL DL cR DR d' true true [] σL' σR' oR.2
          | 0 => false)
       | none => false) ||
      checkPair I dec keep X cr oL.1 oR.1 oR.2

/-- The entry segment from two supplied sides, then every cut; the exits outside both domains,
    the listed callee entries inside both. -/
def checkWithCFrom (keep : List Reg) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) (X : Cert)
    (left right : Side) : Bool :=
  X.cuts.all (fun C => C.wf && C.keepsEntryMemories X) &&
    checkSegC I dec keep X cL DL cR DR callDepth true true [] left right (factsPath X.pre) &&
    (X.cuts.all fun C =>
      checkSegC I dec keep X cL DL cR DR callDepth C.stepL C.stepR C.carry
        (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL)
        (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR) (factsPath C.facts)) &&
    X.exits.all (fun p => !I.inDom DL p && !I.inDom DR p) &&
    X.same.all (fun p => I.inDom DL p && I.inDom DR p)

/-- The checker with same-callee calls, from the standard entries. -/
def checkWithC (keep : List Reg) (cL : Img) (DL : DomT) (eL : Word) (cR : Img) (DR : DomT)
    (eR : Word) (X : Cert) : Bool :=
  checkWithCFrom I (decLem X.lemmas dec) keep cL DL cR DR X (entrySide eL) (X.rightEntry eR)
end

theorem eval_below {b : Nat} {ρ ρ' : Env} (hw : ∀ i, i < b → ρ'.w i = ρ.w i)
    (hm : ∀ j, j < b → ρ'.m j = ρ.m j) (hh : ρ'.h = ρ.h) (hu : ρ'.u = ρ.u) :
    ∀ t : Tm, below b t = true → t.eval ρ' = t.eval ρ := by
  intro t
  induction t with
  | var i => intro h; simp only [below, decide_eq_true_eq] at h; simp [Tm.eval, hw i h]
  | mvar j => intro h; simp only [below, decide_eq_true_eq] at h; simp [Tm.eval, hm j h]
  | hv s r => intro _; simp [Tm.eval, hh]
  | uf k x y z ihx ihy ihz =>
    intro h; simp only [below, Bool.and_eq_true] at h
    simp only [Tm.eval, ihx h.1.1, ihy h.1.2, ihz h.2, hu]
  | ite c x y ihc ihx ihy =>
    intro h; simp only [below, Bool.and_eq_true] at h
    simp only [Tm.eval, ihc h.1.1, ihx h.1.2, ihy h.2]
  | _ => intro h; simp_all [below, Tm.eval]

theorem frameOf_mem {X : Cert} {p : Word} {K : Nat} (h : frameOf X p = some K) :
    (p, K) ∈ X.frames := by
  unfold frameOf at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have he := List.find?_some hq
  simp only [beq_iff_eq] at he
  rw [← he]; exact List.mem_of_find?_eq_some hq

variable {Img DomT : Type} {M : Mach Img DomT}

variable (M) in
/-- Calls of the entries `es` are single steps: from a live state at a listed entry, a step
    goes to the return address in `ra`, live and `xinit`; two such steps from the same entry
    whose states agree on the registers but `ra` and on the memory end in states that agree on
    them again (whatever the code images); and a call returning to a named call site `(p, K)` of
    `fr` keeps the registers `kp` and the memory `[sp, sp + K)` (`frame`). -/
structure SameCalls (ra sp : Nat) (kp : List Reg) (es : List Word) (fr : List (Word × Nat)) :
    Prop where
  step : ∀ c u w, M.pc u ∈ es → M.live u → M.step c u w →
    M.pc w = M.reg u ra ∧ M.live w ∧ M.xinit w
  det : ∀ c c' u u' w w', M.pc u ∈ es → M.pc u' = M.pc u → M.step c u w → M.step c' u' w' →
    (∀ r, r < 32 → r ≠ ra → M.reg u r = M.reg u' r) → M.mem u = M.mem u' →
    (∀ r, r < 32 → r ≠ ra → M.reg w r = M.reg w' r) ∧ M.mem w = M.mem w'
  frame : ∀ c u w K, M.pc u ∈ es → M.live u → M.step c u w → (M.reg u ra, K) ∈ fr →
    (∀ r ∈ kp, M.reg w r.val = M.reg u r.val) ∧
      ∀ x : Word, (x - M.reg u sp).toNat < K → M.mem w x = M.mem u x

section
variable {I : Isa Img DomT} {dec : Path → Tm → Option Bool} {keep : List Reg} {cL cR : Img}
  {DL DR : DomT} {X : Cert}

private theorem lit_W (ρ : Env) (w : Word) : (Tm.lit w).W ρ = w := by
  simp [Tm.W, Tm.eval]

theorem frameMem_M {sp m : Tm} {b K : Nat} {ρ : Env} {Mw mu : Mem} {s : Word}
    (hsp : sp.W ρ = s) (hm : m.M ρ = mu) (hmf : ρ.m b = Mw) (hK : K < 2 ^ 32)
    (hfr : ∀ x : Word, (x - s).toNat < K → Mw x = mu x) :
    ∀ n, 8 * n ≤ K → (frameMem sp m b n).M ρ = Mw
  | 0, _ => by simp [frameMem, Tm.M, Tm.eval, hmf]
  | n + 1, hn => by
    have ih := frameMem_M hsp hm hmf hK hfr n (by omega)
    funext x
    show writeLE ((frameMem sp m b n).M ρ) (sp.W ρ + BitVec.ofNat 64 (8 * n))
      ((norm (.ld .ld m (.rop .add sp (.lit (BitVec.ofNat 64 (8 * n)))))).W ρ).toNat 8 x = Mw x
    rw [norm_W]
    show writeLE ((frameMem sp m b n).M ρ) (sp.W ρ + BitVec.ofNat 64 (8 * n))
      (read64 (m.M ρ) (sp.W ρ + BitVec.ofNat 64 (8 * n))).toNat 8 x = Mw x
    rw [ih, hsp, hm]
    have hv : (read64 mu (s + BitVec.ofNat 64 (8 * n))).toNat =
        readLE mu (s + BitVec.ofNat 64 (8 * n)) 8 := by
      unfold read64; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_eq (NoCompiler.Machine.readLE_lt _ _ 8) (by rfl))
    rw [hv]
    by_cases hx : (x - (s + BitVec.ofNat 64 (8 * n))).toNat < 8
    · rw [writeLE_readLE _ _ 8 _ _ (by omega) hx]
      have h8 : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by simp; omega
      exact (hfr x (by bv_omega)).symm
    · rw [writeLE_other _ _ _ _ _ (by omega)]

/-- The valuation after a call: from `b` on, `b + 2r + s` is `f s r`. -/
def postW (b : Nat) (f : Nat → Nat → Word) (w0 : Nat → Word) (i : Nat) : Word :=
  if b ≤ i then f ((i - b) % 2) ((i - b) / 2) else w0 i

theorem postW_at {b : Nat} {f : Nat → Nat → Word} {w0 : Nat → Word} (r s : Nat) (hs : s < 2) :
    postW b f w0 (b + 2 * r + s) = f s r := by
  unfold postW; rw [if_pos (by omega)]; congr 1 <;> omega

theorem postW_lt {b i : Nat} {f : Nat → Nat → Word} {w0 : Nat → Word} (h : i < b) :
    postW b f w0 i = w0 i := by
  unfold postW; rw [if_neg (by omega)]

theorem afterCall_rep {keep : List Reg} {ra sp : Nat} {σ : Side} {side b : Nat} {p : Word}
    {K : Option Nat} {ρ ρc : Env} {u w : M.S}
    (hrep : Rep M ra ρ σ u) (hpc : M.pc w = p) (hlive : M.live w) (hxi : M.xinit w)
    (hw : ∀ i, i < b → ρc.w i = ρ.w i) (hm : ∀ j, j < b → ρc.m j = ρ.m j) (hh : ρc.h = ρ.h)
    (hu : ρc.u = ρ.u)
    (hsh : ∀ r, r < 32 → r ≠ ra → ρc.w (b + 2 * r) = M.reg w r)
    (hown : ρc.w (b + 2 * ra + side) = M.reg w ra)
    (hx : ∀ r, 64 ≤ r → ρc.w (b + 2 * r + side) = M.xw w r)
    (hkeep : K.isSome = true → ∀ r ∈ keep, M.reg w r.val = M.reg u r.val)
    (hbk : K.isSome = true → ∀ r ∈ keep, below b (σ.regs r.val) = true)
    (hmem : M.mem w = (frameMem (σ.regs sp) σ.mem b ((K.getD 0) / 8)).M ρc) :
    Rep M ra ρc (afterCall keep ra sp σ side b p K) w := by
  refine ⟨?_, hlive, ?_, ?_, hmem, ?_⟩
  · show M.pc w = p; exact hpc
  · intro r hr
    simp only [get, afterCall]
    split
    · rename_i h
      obtain ⟨-, hs, hk⟩ := h
      obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp hk
      have hqv : q.val = r := by simpa using hqe
      subst hqv
      rw [hkeep hs q hq, hrep.2.2.1 q.val q.isLt]
      simp only [get, Tm.W]
      rw [eval_below hw hm hh hu _ (hbk hs q hq)]
    · split
      · rename_i _ h; simp only [Tm.W, Tm.eval, V.W_w]; rw [hsh r h.1 h.2]
      · rename_i _ h2
        have : r = ra := by omega
        subst this; simp only [Tm.W, Tm.eval, V.W_w]; rw [hown]
  · intro k _ hk
    have e : get (afterCall keep ra sp σ side b p K) (32 + k) = .var (b + 2 * (32 + k) + side) := by
      simp only [get, afterCall]; rw [if_neg (by omega), if_neg (by omega)]
    rw [e] at hk; simp [Tm.isB] at hk
  · apply M.xrep_init ρc _ w hxi
    intro r hr
    have e : (afterCall keep ra sp σ side b p K).regs r = .var (b + 2 * r + side) := by
      simp only [afterCall]; rw [if_neg (by omega), if_neg (by omega)]
    rw [e]; exact ⟨(fun _ h => by cases h), by simp only [Tm.W, Tm.eval, V.W_w]; exact hx r hr⟩

/-- Segments with call pairs, by induction on the steps left (as `seg_sound_with`). -/
theorem segC_sound (hI : Sym M I) (hdec : DecSound dec) {left right : Side}
    (hck : checkWithCFrom I dec keep cL DL cR DR X left right = true)
    (hsc : SameCalls M I.ra I.sp keep X.same X.frames) (s0 sL sR : M.S) (rightMem : Mem) :
    ∀ n d (stL stR : Bool) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) (ρ : Env)
      (uL uR : M.S) (nL nR : Nat), nL + nR = n → (stL || stR) = true →
      checkSegC I dec keep X cL DL cR DR d stL stR cr σL σR P = true →
      (stL = true → σL.pc.isSome) → (stR = true → σR.pc.isSome) →
      Ctx I ρ s0 DL DR X.entryMemR rightMem → Rep M I.ra ρ σL uL → Rep M I.ra ρ σR uR →
      P.Holds ρ → RunN (M := M) cL DL nL uL sL → RunN (M := M) cR DR nR uR sR →
      FinalFrom keep I X.outs X.zone s0 sL sR rightMem := by
  have hck' := hck
  unfold checkWithCFrom at hck'
  simp only [Bool.and_eq_true, List.all_eq_true] at hck'
  obtain ⟨⟨⟨⟨hwfs, _⟩, hcuts⟩, hexits⟩, hsame⟩ := hck'
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro d stL stR cr σL σR P ρ uL uR nL nR hn hst hseg hsL hsR hctx hL hR hP hrL hrR
  -- entering a cut that holds of two states with fewer steps left
  have enter : ∀ C ∈ X.cuts, ∀ (ρ' : Env) (vL vR : M.S) (kL kR : Nat), kL + kR < n →
      CutHolds (M := M) I.ra C ρ' (ρ.w I.ra) vL vR → ρ'.w I.ra = ρ.w I.ra →
      Ctx I (startEnv (M := M) ρ' vL vR) s0 DL DR X.entryMemR rightMem →
      RunN (M := M) cL DL kL vL sL → RunN (M := M) cR DR kR vR sR →
      FinalFrom keep I X.outs X.zone s0 sL sR rightMem := by
    intro C hCm ρ' vL vR kL kR hlt hcut hra hctx' hrunL hrunR
    have hwf := (hwfs C hCm)
    have hwf1 := hwf.1
    have hwf' := hwf1
    simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hwf'
    have hstC : (C.stepL || C.stepR) = true := by simp [hwf'.1.2]
    obtain ⟨rL, rR⟩ := cutSide_rep (M := M) hwf1 hcut hra
    refine ih (kL + kR) hlt callDepth _ _ _ _ _ _ _ _ _ kL kR rfl hstC (hcuts C hCm)
      (by intro h; unfold cutSide Cut.pcLo; rcases hwf'.2 with h' | h' <;> simp_all)
      (by simp [cutSide]) hctx' rL rR (factsPath_holds (fun f hf => ?_)) hrunL hrunR
    have := hcut.2.2.2.2.2.2.2.2.2.2.1 f hf
    unfold startEnv
    rw [Tm.B, noHv_eval _ f (by
      simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf1
      exact hwf1.1.1.1.1.2 f hf), ← Tm.B]
    exact this
  unfold checkSegC at hseg
  split at hseg
  · cases hseg
  · rename_i outsL hexL
    obtain ⟨oL, hoL, hPL, u'L, mL, hrepL, hrunL, hmL, -⟩ :=
      sideRun_sound hI (cfgC (cfgL I dec X cL DL) X) rfl hdec (resolveP_ld hdec) (callsOk_nil rfl)
        hctx.retOk hctx.uf hexL hL hP hsL hrL
    have hseg' := List.all_eq_true.1 hseg oL hoL
    split at hseg'
    · cases hseg'
    · rename_i outsR hexR
      obtain ⟨oR, hoR, hPR, u'R, mR, hrepR, hrunR, hmR, -⟩ :=
        sideRun_sound hI (cfgC (cfgR I dec X cR DR) X) rfl hdec (resolveP_ld hdec)
          (callsOk_nil rfl) hctx.retOk hctx.uf hexR hR hPL hsR hrR
      have hlt : mL + mR < n := by
        subst hn
        cases stL <;> cases stR <;> simp at hst hmL hmR <;> omega
      have hpair := List.all_eq_true.1 hseg' oR hoR
      rcases Bool.or_eq_true_iff.mp hpair with hcall | hpair
      · -- two calls of the same listed callee, continued after them
        split at hcall
        · rename_i σL' σR' hnext
          split at hcall
          rename_i d'
          unfold callNext at hnext
          split at hnext
          · rename_i pL pR rL rR hpl hpr hgL hgR
            split at hnext
            · rename_i hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at hnext
              obtain ⟨hσL, hσR⟩ := hnext
              subst hσL; subst hσR
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcond
              obtain ⟨⟨⟨⟨⟨⟨⟨heq, hes⟩, hem⟩, hregs⟩, hmem⟩, hts⟩, hKL⟩, hKR⟩ := hcond
              subst heq
              have hes' : pL ∈ X.same := List.contains_iff_mem.mp hes
              have hb32 : 32 ≤ callBound keep I.sp oL.1 oR.1 oR.2 := by unfold callBound; omega
              generalize callBound keep I.sp oL.1 oR.1 oR.2 = b at hts hb32 hcall
              have hdom := hsame pL hes'
              have pcL : M.pc u'L = pL := by have := hrepL.1; rw [hpl] at this; exact this
              have pcR : M.pc u'R = pL := by have := hrepR.1; rw [hpr] at this; exact this
              have inL : M.inD DL u'L :=
                ⟨by rw [pcL]; exact (hI.inDom_iff DL pL).1 hdom.1, hrepL.2.1⟩
              have inR : M.inD DR u'R :=
                ⟨by rw [pcR]; exact (hI.inDom_iff DR pL).1 hdom.2, hrepR.2.1⟩
              cases hrunL with
              | done hf => exact absurd inL hf
              | @step kL _ wL _ _ hsL' tailL =>
              cases hrunR with
              | done hf => exact absurd inR hf
              | @step kR _ wR _ _ hsR' tailR =>
              have huL : M.pc u'L ∈ X.same := by rw [pcL]; exact hes'
              have huR : M.pc u'R ∈ X.same := by rw [pcR]; exact hes'
              obtain ⟨hpwL, hlwL, hxwL⟩ := hsc.step cL u'L wL huL hrepL.2.1 hsL'
              obtain ⟨hpwR, hlwR, hxwR⟩ := hsc.step cR u'R wR huR hrepR.2.1 hsR'
              have raL : M.reg u'L I.ra = rL := by
                rw [← hrepL.get hI.ra_lt, hgL]; exact lit_W ρ rL
              have raR : M.reg u'R I.ra = rR := by
                rw [← hrepR.get hI.ra_lt, hgR]; exact lit_W ρ rR
              have hin : ∀ r, r < 32 → r ≠ I.ra → M.reg u'L r = M.reg u'R r := by
                intro r hr hne
                have h1 := hregs r (List.mem_range.mpr hr)
                simp only [Bool.or_eq_true, beq_iff_eq] at h1
                rcases h1 with h1 | h1
                · exact absurd h1 hne
                · rw [← hrepL.get hr, ← hrepR.get hr]
                  exact eqUnder_sound hdec 4 _ _ _ h1 hPR
              have hm : M.mem u'L = M.mem u'R := by
                funext x
                rw [hrepL.2.2.2.2.1, hrepR.2.2.2.2.1]
                exact memEq_sound I ρ (fun a b h => eqUnder_sound hdec 4 _ a b h hPR) hmem x
                  (fun _ h => by cases h)
              obtain ⟨hout, hmw⟩ := hsc.det cL cR u'L u'R wL wR huL (by rw [pcL, pcR]) hsL' hsR'
                hin hm
              -- what a named call site keeps
              have hkf : ∀ (c : Img) (u w : M.S) (rr : Word), M.pc u ∈ X.same → M.live u →
                  M.step c u w → M.reg u I.ra = rr →
                  ((frameOf X rr).isSome = true → ∀ r ∈ keep, M.reg w r.val = M.reg u r.val) ∧
                  ∀ x : Word, (x - M.reg u I.sp).toNat < (frameOf X rr).getD 0 →
                    M.mem w x = M.mem u x := by
                intro c u w rr hu hl hs hr
                cases hK : frameOf X rr with
                | none => exact ⟨(fun h => by cases h), (fun x hx => by simp at hx)⟩
                | some K =>
                  have := hsc.frame c u w K hu hl hs (hr ▸ frameOf_mem hK)
                  exact ⟨fun _ => this.1, fun x hx => this.2 x (by simpa using hx)⟩
              obtain ⟨hkL, hfL⟩ := hkf cL u'L wL rL huL hrepL.2.1 hsL' raL
              obtain ⟨hkR, hfR⟩ := hkf cR u'R wR rR huR hrepR.2.1 hsR' raR
              -- the valuation after the calls
              let f : Nat → Nat → Word := fun s r =>
                if s = 0 then (if r < 32 then M.reg wL r else M.xw wL r)
                else (if r < 32 then M.reg wR r else M.xw wR r)
              let ρc : Env :=
                { ρ with w := postW b f ρ.w, m := fun j => if j = b then M.mem wL else ρ.m j }
              have hw : ∀ i, i < b → ρc.w i = ρ.w i := fun i hi => postW_lt hi
              have hm' : ∀ j, j < b → ρc.m j = ρ.m j := fun j hj => if_neg (by omega)
              have hts' : ∀ t ∈ callTerms keep I.sp oL.1 oR.1 oR.2, t.eval ρc = t.eval ρ :=
                fun t ht => eval_below hw hm' rfl rfl t (hts t ht)
              have pw : ∀ r s, s < 2 → ρc.w (b + 2 * r + s) = f s r := fun r s hs => postW_at r s hs
              have pw0 : ∀ r, ρc.w (b + 2 * r) = f 0 r := fun r => pw r 0 (by omega)
              have mk : ∀ (σ : Side) (u : M.S), Rep M I.ra ρ σ u → σ.regs I.sp ∈
                  callTerms keep I.sp oL.1 oR.1 oR.2 → σ.mem ∈ callTerms keep I.sp oL.1 oR.1 oR.2 →
                  (σ.regs I.sp).W ρc = M.reg u I.sp ∧ σ.mem.M ρc = M.mem u := by
                intro σ u hr h1 h2
                refine ⟨?_, ?_⟩
                · show (σ.regs I.sp).W ρc = _
                  unfold Tm.W; rw [hts' _ h1]; exact (hr.get hI.sp_lt)
                · unfold Tm.M; rw [hts' _ h2]; exact hr.2.2.2.2.1.symm
              have mL := mk oL.1 u'L hrepL (by simp [callTerms]) (by simp [callTerms])
              have mR := mk oR.1 u'R hrepR (by simp [callTerms]) (by simp [callTerms])
              have hrepL' : Rep M I.ra ρc (afterCall keep I.ra I.sp oL.1 0 b rL (frameOf X rL)) wL :=
                afterCall_rep hrepL (by rw [hpwL, raL]) hlwL hxwL hw hm' rfl rfl
                  (fun r hr _ => by rw [pw0]; simp [f, hr])
                  (by rw [pw _ 0 (by omega)]; simp [f, hI.ra_lt])
                  (fun r hr => by rw [pw _ 0 (by omega)]; simp [f, show ¬ r < 32 by omega])
                  hkL
                  (fun _ r hr => hts _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
                      (List.mem_append_left _ (List.mem_map.2 ⟨r, hr, rfl⟩))))))))
                  (frameMem_M mL.1 mL.2 (if_pos rfl) hKL hfL _ (by omega)).symm
              have hrepR' : Rep M I.ra ρc (afterCall keep I.ra I.sp oR.1 1 b rR (frameOf X rR)) wR :=
                afterCall_rep hrepR (by rw [hpwR, raR]) hlwR hxwR hw hm' rfl rfl
                  (fun r hr hne => by rw [pw0]; simp [f, hr]; exact hout r hr hne)
                  (by rw [pw _ 1 (by omega)]; simp [f, hI.ra_lt])
                  (fun r hr => by rw [pw _ 1 (by omega)]; simp [f, show ¬ r < 32 by omega])
                  hkR
                  (fun _ r hr => hts _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
                      (List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩))))))))
                  (by
                    rw [← hmw]
                    exact (frameMem_M mR.1 mR.2 (if_pos rfl) hKR
                      (fun x hx => by rw [hmw]; exact hfR x hx) _ (by omega)).symm)
              have hctxc : Ctx I ρc s0 DL DR X.entryMemR rightMem := by
                have e1 : ρc.w I.ra = ρ.w I.ra := hw _ (by have := hI.ra_lt; omega)
                refine ⟨e1 ▸ hctx.retL, e1 ▸ hctx.retR, e1 ▸ hctx.retOk, ?_, hctx.uf, ?_⟩
                · intro i hi; rw [hw i (by omega)]; exact hctx.regs i hi
                · intro h; exact absurd hem h
              have hPc : oR.2.Holds ρc := by
                intro q hq
                have := hts' q.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
                    (List.mem_map.2 ⟨q, hq, rfl⟩))))))
                unfold Tm.B; rw [this]; exact hPR q hq
              exact ih (kL + kR) (by omega) d' true true [] _ _ oR.2 ρc wL wR kL kR rfl rfl hcall
                (fun _ => rfl) (fun _ => rfl) hctxc hrepL' hrepR' hPc tailL tailR
            · cases hnext
          · cases hnext
          · cases hcall
        · cases hcall
      · -- the default pair checks
        unfold checkPair checkPairUsing at hpair
        split at hpair
        · -- both returned
          rename_i hpl hpr
          have fL : ¬ M.inD DL u'L := by
            unfold Mach.inD; have := hrepL.1; rw [hpl] at this; rw [this]
            exact fun h => hctx.retL h.1
          have fR : ¬ M.inD DR u'R := by
            unfold Mach.inD; have := hrepR.1; rw [hpr] at this; rw [this]
            exact fun h => hctx.retR h.1
          have eL := hrunL.final fL
          have eR := hrunR.final fR
          subst eL; subst eR
          obtain ⟨cutOk, rest⟩ := Bool.and_eq_true_iff.mp hpair
          obtain ⟨regs, memory⟩ := Bool.and_eq_true_iff.mp rest
          exact final_obs hI hdec hPR cutOk regs memory hctx hrepL hrepR (by rw [hpl, hpr])
        · rename_i pL pR hpl hpr
          split at hpair
          · -- both at a cut
            rename_i C hC
            have hCe := List.find?_some hC
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCe
            have hCm := List.mem_of_find?_eq_some hC
            have hcc := (Bool.and_eq_true_iff.mp hpair).1
            have hwf := (hwfs C hCm)
            have hcut := checkCut_sound hI hdec hcc hrepL hrepR
              (by rw [hpl]; unfold Cut.pcLo; simp [hCe.1.1, hCe.1.2]) (by rw [hpr, hCe.2]) hPR
            have hnra : I.ra ∉ C.vars := fun hm => by
              have hwf1 := hwf.1
              simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf1
              have := hwf1.1.1.1.1.1.1.1 I.ra hm; have := hI.ra_lt; omega
            exact enter C hCm _ u'L u'R mL mR hlt hcut
              (by simp [Env.cutUsing, pin_none hnra])
              (hctx.cut hI hwf.1 hwf.2 cr oL.1 oR.1 u'L u'R) hrunL hrunR
          · -- both at one exit address, outside both domains: the runs have ended there
            simp only [Bool.and_eq_true, beq_iff_eq] at hpair
            obtain ⟨⟨heq, hex⟩, hfin⟩ := hpair
            subst heq
            have hout := hexits pL (List.contains_iff_mem.mp hex)
            simp only [Bool.not_eq_true'] at hout
            have fL : ¬ M.inD DL u'L := by
              unfold Mach.inD; have := hrepL.1; rw [hpl] at this; rw [this]
              exact fun h => by rw [(hI.inDom_iff DL pL).2 h.1] at hout; cases hout.1
            have fR : ¬ M.inD DR u'R := by
              unfold Mach.inD; have := hrepR.1; rw [hpr] at this; rw [this]
              exact fun h => by rw [(hI.inDom_iff DR pL).2 h.1] at hout; cases hout.2
            have eL := hrunL.final fL
            have eR := hrunR.final fR
            subst eL; subst eR
            obtain ⟨cutOk, rest⟩ := Bool.and_eq_true_iff.mp hfin
            obtain ⟨regs, memory⟩ := Bool.and_eq_true_iff.mp rest
            exact final_obs hI hdec hPR cutOk regs memory hctx hrepL hrepR (by rw [hpl, hpr])
        · -- the left side has returned, the right one at a cut
          rename_i pR hpl hpr
          split at hpair
          · rename_i C hC
            have hCe := List.find?_some hC
            simp only [Bool.and_eq_true, beq_iff_eq] at hCe
            have hCm := List.mem_of_find?_eq_some hC
            have hcc := (Bool.and_eq_true_iff.mp hpair).1
            have hwf := (hwfs C hCm)
            have hcut := checkCut_sound hI hdec hcc hrepL hrepR
              (by rw [hpl]; unfold Cut.pcLo; simp [hCe.1]) (by rw [hpr, hCe.2]) hPR
            have hnra : I.ra ∉ C.vars := fun hm => by
              have hwf1 := hwf.1
              simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf1
              have := hwf1.1.1.1.1.1.1.1 I.ra hm; have := hI.ra_lt; omega
            exact enter C hCm _ u'L u'R mL mR hlt hcut
              (by simp [Env.cutUsing, pin_none hnra])
              (hctx.cut hI hwf.1 hwf.2 cr oL.1 oR.1 u'L u'R) hrunL hrunR
          · cases hpair
        · cases hpair

/-- **Soundness with same-callee calls.** As `checkWith_sound`, for a machine whose calls of the
    listed entries (`Cert.same`) are single input-determined steps (`SameCalls`). -/
theorem checkWithC_sound (hI : Sym M I) (hdec : DecSound dec) {eL eR : Word}
    (hck : checkWithC I dec keep cL DL eL cR DR eR X = true)
    (hsc : SameCalls M I.ra I.sp keep X.same X.frames) (s sL sR : M.S)
    (hpc : M.pc s = eL) (hlive : M.live s) (hretL : ¬ M.inDom DL (M.retPc (M.reg s I.ra)))
    (hretR : ¬ M.inDom DR (M.retPc (M.reg s I.ra))) (hretOk : M.retOk (M.reg s I.ra))
    (hpre : Pre X s) (hrL : Core.Run (M.step cL) (M.inD DL) s sL)
    (hrR : Core.Run (M.step cR) (M.inD DR) (M.setPc s eR) sR)
    (hxinit : M.xinit s) (heR : M.pcValid eR) :
    Final keep I X.outs X.zone s sL sR := by
  have era : (entryEnv s).w I.ra = M.reg s I.ra := by simp [entryEnv, regN, hI.ra_lt]
  have hctx : Ctx I (entryEnv s) s DL DR X.entryMemR (M.mem (M.setPc s eR)) :=
    ⟨by rw [era]; exact hretL, by rw [era]; exact hretR, by rw [era]; exact hretOk,
      fun i hi => by simp [entryEnv, regN, hi], rfl, fun _ => ⟨rfl, (M.setPc_mem s eR).symm⟩⟩
  have hR : Rep M I.ra (entryEnv s) (X.rightEntry eR) (M.setPc s eR) := by
    have e : entryEnv (M := M) (M.setPc s eR) = entryEnv s := by
      have : regN (M := M) (M.setPc s eR) = regN s := by
        funext r; simp [regN, M.setPc_reg, M.setPc_xw]
      simp only [entryEnv, this, M.setPc_mem]
    have := entrySide_rep I.ra (M.setPc s eR) eR (M.setPc_pc s eR heR)
      ((M.setPc_live s eR).2 hlive) ((M.setPc_xinit s eR).2 hxinit)
    rw [e] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, M.setPc_mem s eR, this.2.2.2.2.2⟩
  obtain ⟨nL, stepsL⟩ := hrL.toN
  obtain ⟨nR, stepsR⟩ := hrR.toN
  have hck' := hck
  unfold checkWithC checkWithCFrom at hck'
  simp only [Bool.and_eq_true] at hck'
  obtain ⟨pc, liveL, liveR, regs, mem, xiL, xiR⟩ :=
    segC_sound hI (decLem_sound hdec) hck hsc s sL sR (M.mem (M.setPc s eR)) (nL + nR) callDepth true true []
      (entrySide eL) (X.rightEntry eR) (factsPath X.pre) (entryEnv s) s (M.setPc s eR) nL nR rfl rfl
      hck'.1.1.1.2 (fun _ => rfl) (fun _ => rfl) hctx (entrySide_rep I.ra s eL hpc hlive hxinit) hR
      (factsPath_holds hpre) stepsL stepsR
  exact ⟨pc, liveL, liveR, regs, fun x hx => mem x hx (congrFun (M.setPc_mem s eR).symm x),
    xiL, xiR⟩

end

end NoCompiler.Rel.Gen
