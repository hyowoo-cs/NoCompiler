import NoCompiler.Deployment.Binding.ThumbObject
import NoCompiler.ISA.Armv7EM.Rel.Spec

/-! PC transport for Thumb instructions whose addresses and operands do not
    expose the code placement. -/
namespace NoCompiler.Deployment.Binding.ThumbCanonical

open NoCompiler.ISA.Armv7EM

def shiftPc (d : Addr32) (s : State) : State := s.setPc (s.pc + d)

inductive Safe : Instr → Type
  | nop : Safe (.nop width)
  | branch : Safe (.b off width)
  | cond : Safe (.bCond cc off width)
  | immediate : Safe (.movImm rd imm flags it carry width)
  | addConst : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → Safe (.addImm rd rn imm flags it width)
  | addShifted : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.addReg rd rn rm shift amt flags it width)
  | shiftByReg : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rn ≠ Reg4.pc → rm ≠ Reg4.pc →
      Safe (.shiftReg op rd rn rm flags it width)
  | shiftByImm : rd ≠ Reg4.pc → rd ≠ Reg4.sp → rm ≠ Reg4.pc →
      Safe (.shiftImm op rd rm amt flags it width)
  | loadOffset : rt ≠ Reg4.pc → rt ≠ Reg4.sp → rn ≠ Reg4.pc →
      Safe (.ldr w signed rt rn (.off imm) width)
  | storeOffset : rt ≠ Reg4.pc → rn ≠ Reg4.pc → Safe (.str w rt rn (.off imm) width)

def safe : (i : Instr) → Option (Safe i)
  | .nop .. => some .nop
  | .b .. => some .branch
  | .bCond .. => some .cond
  | .movImm .. => some .immediate
  | .addImm rd rn .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc then
      some (.addConst h.1 h.2.1 h.2.2) else none
  | .addReg rd rn rm .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.addShifted h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .shiftReg _ rd rn rm .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rn ≠ Reg4.pc ∧ rm ≠ Reg4.pc then
      some (.shiftByReg h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .shiftImm _ rd rm .. => if h : rd ≠ Reg4.pc ∧ rd ≠ Reg4.sp ∧ rm ≠ Reg4.pc then
      some (.shiftByImm h.1 h.2.1 h.2.2) else none
  | .ldr _ _ rt rn (.off _) _ => if h : rt ≠ Reg4.pc ∧ rt ≠ Reg4.sp ∧ rn ≠ Reg4.pc then
      some (.loadOffset h.1 h.2.1 h.2.2) else none
  | .str _ rt rn (.off _) _ => if h : rt ≠ Reg4.pc ∧ rn ≠ Reg4.pc then
      some (.storeOffset h.1 h.2) else none
  | _ => none

private theorem parityShift (a d : Addr32) (even : d.getLsbD 0 = false) :
    (a+d).getLsbD 0 = a.getLsbD 0 := by bv_decide

set_option maxHeartbeats 1200000 in
theorem execShift (prof : Profile) (d : Addr32) (s : State) {i : Instr}
    (even : d.getLsbD 0 = false) (ok : Safe i) :
    exec prof i (shiftPc d s) = (exec prof i s).map (shiftPc d) := by
  have low (q : Addr32) : (q+d)[0] = q[0] := parityShift q d even
  have swap (a b : Addr32) : a + d + b = a + b + d := by bv_omega
  cases ok <;>
    simp [exec, shiftPc, itIllegal, Instr.isBranch, spWriteGuard, Instr.width,
      State.setPc, State.advanceIT, State.inITBlock, State.lastInITBlock, State.currentCond, swap, low]
  all_goals try simp_all [State.reg, State.setPc, spWriteOk, evalAddrMode]
  all_goals
    repeat' (split <;> simp_all [State.setReg, State.setNZC, State.setNZCV, State.setMem,
      State.setPc, shiftPc, low, State.reg, spWriteOk, evalAddrMode])
  case cond.isFalse =>
    rename_i cc off width _
    by_cases it : s.itState.toNat &&& 15 = 0 <;>
      by_cases taken : condHolds cc s.flagN s.flagZ s.flagC s.flagV = true <;>
      by_cases odd : (s.pc + 4#32 + BitVec.ofInt 32 off)[0] = true <;>
      simp only [it, taken, odd, ite_eq_left, ite_eq_right, Option.map_some,
        Option.map_none, Bool.false_eq_true, if_false, shiftPc, State.setPc]

open NoCompiler.ISA.Armv7EM.Rel

def dom (base : Addr32) (hs : Array Halfword) : Dom32 := [(base, hs.size * 2)]

def checkedWords (hs : Array Halfword) : Bool :=
  (List.range (hs.size * 2)).all fun off =>
    ((⟨0, hs⟩ : Code).instr (BitVec.ofNat 32 off)).all fun i => (safe i).isSome

private theorem instrShift (base d : Addr32) (hs : Array Halfword) (p : Addr32)
    (even : d.getLsbD 0 = false) :
    (⟨base+d, hs⟩ : Code).instr (p+d) = (⟨base, hs⟩ : Code).instr p := by
  have fetch (q : Addr32) :
      (⟨base+d, hs⟩ : Code).fetch16 (q+d) = (⟨base, hs⟩ : Code).fetch16 q := by
    have diff : q+d-(base+d) = q-base := by bv_omega
    have low : (q+d)[0] = q[0] := parityShift q d even
    simp [Code.fetch16, low, diff, -BitVec.toNat_sub]
  have next : p+d+2#32 = p+2#32+d := by bv_omega
  unfold Code.instr Code.fetchRaw
  rw [fetch, next, fetch]

private theorem allowed {i : Instr} (prof : Profile) (d : Addr32) (s : State)
    (ok : Safe i) (prior : InstrOk prof Perm32.top i s) :
    InstrOk prof Perm32.top i (shiftPc d s) := by
  cases ok <;> simpa [InstrOk, access, shiftPc, State.setPc, State.inITBlock,
    State.lastInITBlock, State.currentCond, evalAddrMode, State.reg, *] using prior

private theorem domShift (base d : Addr32) (hs : Array Halfword) (s : State) :
    InD (dom (base+d) hs) (shiftPc d s) ↔ InD (dom base hs) s := by
  have diff : s.pc+d-(base+d) = s.pc-base := by bv_omega
  simp [InD, dom, NoCompiler.Machine.Dom.mem, shiftPc, State.setPc, diff, -BitVec.toNat_sub]

private theorem runCanonical {base : Addr32} {hs : Array Halfword} {s t : State}
    (prof : Profile) (even : (-base).getLsbD 0 = false) (ok : checkedWords hs = true)
    (run : Run prof ⟨base, hs⟩ (dom base hs) s t) :
    Run prof ⟨0, hs⟩ (dom 0 hs) (shiftPc (-base) s) (shiftPc (-base) t) := by
  have zero : base + -base = 0 := by bv_omega
  have toOffset (q : Addr32) : q + -base = q-base := by bv_omega
  induction run with
  | done done =>
    exact .done fun inside => done ((domShift base (-base) hs _).mp (zero.symm ▸ inside))
  | @step s u t inside one _ tail =>
    have active : InD (dom 0 hs) (shiftPc (-base) s) :=
      zero ▸ (domShift base (-base) hs _).mpr inside
    refine .step active ?_ tail
    cases one with
    | @exec i live di permitted acted =>
      have normalized := instrShift base (-base) hs s.pc even
      rw [zero, di] at normalized
      have qOffset : (s.pc-base).toNat < hs.size * 2 := by
        simpa [dom, NoCompiler.Machine.Dom.mem, -BitVec.toNat_sub] using inside.1
      have index : BitVec.ofNat 32 (s.pc-base).toNat = s.pc-base := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have verdict := List.all_eq_true.mp ok _ (List.mem_range.mpr qOffset)
      change ((⟨0,hs⟩ : Code).instr (BitVec.ofNat 32 (s.pc-base).toNat)).all
        (fun i => (safe i).isSome) = true at verdict
      rw [index, ← toOffset, normalized] at verdict
      change (safe i).isSome = true at verdict
      cases h : safe i with
      | none => rw [h] at verdict; contradiction
      | some witness =>
        refine .exec live normalized (allowed prof (-base) s witness permitted) ?_
        rw [execShift prof _ s even witness, acted]
        rfl

/-- Transport the existing Thumb-2 relational checker result to an even placement. -/
theorem placed {wl wr : Array Halfword} {pre : State → Prop} {obs : Obs}
    (prof : Profile) (base : Addr32) (even : (-base).getLsbD 0 = false)
    (okL : checkedWords wl = true) (okR : checkedWords wr = true)
    (canonical : PartialEquiv prof ⟨0, wl⟩ (dom 0 wl) 0 ⟨0, wr⟩ (dom 0 wr) 0 pre obs)
    (s l r : State) (entry : s.pc = base)
    (relEntry : RelEntry (dom 0 wl) (dom 0 wr) obs.zone (shiftPc (-base) s))
    (hp : pre (shiftPc (-base) s))
    (left : Run prof ⟨base, wl⟩ (dom base wl) s l)
    (right : Run prof ⟨base, wr⟩ (dom base wr) s r) :
    obs.Eq s l r := by
  have zero : base + -base = 0 := by bv_omega
  have pc0 : (shiftPc (-base) s).pc = 0 := by simp [shiftPc, State.setPc, entry, zero]
  have rightEntry : (shiftPc (-base) s).setPc 0 = shiftPc (-base) s := by
    simp [shiftPc, State.setPc, entry, zero]
  have l0 := runCanonical prof even okL left
  have r0 := runCanonical prof even okR right
  obtain ⟨pc, live, itL, itR, regs, mem⟩ :=
    canonical _ _ _ ⟨pc0, relEntry, hp⟩ l0 (rightEntry.symm ▸ r0)
  have samePc : l.pc = r.pc := by
    change l.pc + -base = r.pc + -base at pc
    bv_omega
  refine ⟨samePc, live, itL, itR, ?_, mem⟩
  intro reg included
  by_cases isPc : reg = Reg4.pc
  · simp [State.reg, isPc, samePc]
  · simpa [State.reg, shiftPc, State.setPc, isPc] using regs reg included

def returnInstr : Instr := .bx Reg4.lr

private def returnWitness : (i : Instr) → Option (PLift (i = returnInstr))
  | .bx r => if h : r = Reg4.lr then some ⟨congrArg Instr.bx h⟩ else none
  | _ => none

private def keepsLink : Instr → Bool
  | .movImm rd .. | .addImm rd .. | .addReg rd .. | .shiftReg _ rd .. | .shiftImm _ rd .. | .ldr _ _ rd .. => decide (rd ≠ Reg4.lr)
  | _ => true

private def stays (length : Nat) (offset : Addr32) (i : Instr) : Bool :=
  let inside (q : Addr32) := decide (q.toNat < length)
  match i with
  | .b off _ => inside (offset + 4#32 + BitVec.ofInt 32 off)
  | .bCond _ off _ => inside (offset + 4#32 + BitVec.ofInt 32 off) &&
      inside (offset + BitVec.ofNat 32 i.width)
  | _ => inside (offset + BitVec.ofNat 32 i.width)

private def returningCheck (length : Nat) (offset : Addr32) (i : Instr) : Bool :=
  (returnWitness i).isSome || ((safe i).isSome && keepsLink i && stays length offset i)

def checkedReturns (hs : Array Halfword) : Bool :=
  (List.range (hs.size * 2)).all fun off =>
    let addr := BitVec.ofNat 32 off
    ((⟨0,hs⟩ : Code).instr addr).all (returningCheck (hs.size * 2) addr)

private def nextPc (i : Instr) (s : State) : Addr32 :=
  match i with
  | .b off _ => s.pc + 4#32 + BitVec.ofInt 32 off
  | .bCond cc off _ =>
    if condHolds cc s.flagN s.flagZ s.flagC s.flagV then s.pc + 4#32 + BitVec.ofInt 32 off
    else s.pc + BitVec.ofNat 32 i.width
  | _ => s.pc + BitVec.ofNat 32 i.width

set_option maxHeartbeats 1200000 in
private theorem execLocalFacts {prof : Profile} {s t : State} {i : Instr}
    (valid : Safe i) (noLink : keepsLink i = true) (it : s.itState = 0)
    (acted : exec prof i s = some t) :
    t.pc = nextPc i s ∧ t.reg Reg4.lr = s.reg Reg4.lr ∧ t.itState = 0 ∧ t.halted = s.halted := by
  have clear : s.inITBlock = false := by simp [State.inITBlock, it]
  have finish (u : State) (pc : Addr32) (h : u.itState = 0) :
      (u.setPc pc).advanceIT = u.setPc pc := by simp [State.advanceIT, State.setPc, State.inITBlock, h]
  by_cases enabled : prof.allowsFeature i.feature = true
  · cases valid
    case nop width =>
      have result : s.setPc (s.pc + BitVec.ofNat 32 width) = t := by
        simpa [exec, enabled, clear, itIllegal, spWriteGuard, Instr.width, finish _ _ it] using acted
      subst t
      exact ⟨rfl,rfl,it,rfl⟩
    case branch off width =>
      by_cases odd : (s.pc + 4#32 + BitVec.ofInt 32 off)[0] = true
      · simp [exec, enabled, clear, itIllegal, spWriteGuard, odd] at acted
      · have result : s.setPc (s.pc + 4#32 + BitVec.ofInt 32 off) = t := by
          simpa [exec, enabled, clear, itIllegal, spWriteGuard, odd, finish _ _ it] using acted
        subst t
        exact ⟨rfl,rfl,it,rfl⟩
    case cond cc off width =>
      by_cases taken : condHolds cc s.flagN s.flagZ s.flagC s.flagV = true
      · by_cases odd : (s.pc + 4#32 + BitVec.ofInt 32 off)[0] = true
        · simp [exec, enabled, clear, itIllegal, spWriteGuard, taken, odd] at acted
        · have result : s.setPc (s.pc + 4#32 + BitVec.ofInt 32 off) = t := by
            simpa [exec, enabled, clear, itIllegal, spWriteGuard, taken, odd] using acted
          subst t
          simp [nextPc, State.setPc, State.reg, taken, it]
      · have result : s.setPc (s.pc + BitVec.ofNat 32 width) = t := by
          simpa [exec, enabled, clear, itIllegal, spWriteGuard, Instr.width, taken] using acted
        subst t
        simp [nextPc, State.setPc, State.reg, Instr.width, taken, it]
    case immediate rd imm flags sup carry width =>
      have rdNe : rd ≠ Reg4.lr := by simpa [keepsLink] using noLink
      by_cases pc : rd = Reg4.pc
      · simp [exec, enabled, clear, itIllegal, spWriteGuard, pc] at acted
      · have writtenIt : (s.setReg rd imm).itState = 0 := by simp [State.setReg, pc, it]
        cases flags with
        | true =>
          let u := (s.setReg rd imm).setNZC imm.msb (imm == 0#32) (carry.getD s.flagC)
          have result : u.setPc (s.pc + BitVec.ofNat 32 width) = t := by
            simpa [exec, enabled, clear, itIllegal, spWriteGuard, Instr.width, pc, u,
              finish u _ writtenIt] using acted
          subst t
          simp [nextPc, State.setPc, State.setNZC, State.setReg, State.reg, Instr.width, it, u,
            pc, Ne.symm rdNe]
        | false =>
          have result : (s.setReg rd imm).setPc (s.pc + BitVec.ofNat 32 width) = t := by
            simpa [exec, enabled, clear, itIllegal, spWriteGuard, Instr.width, pc,
              finish _ _ writtenIt] using acted
          subst t
          simp [nextPc, State.setPc, State.setReg, State.reg, Instr.width, it, pc, Ne.symm rdNe]
    all_goals
      simp_all [exec, enabled, clear, itIllegal, spWriteGuard, spWriteOk, Instr.width, evalAddrMode,
        State.reg, State.setReg, State.setMem, State.setNZC, State.setNZCV, State.setPc, State.advanceIT,
        State.inITBlock, nextPc, keepsLink, Ne.symm]
    all_goals
      repeat' (split at acted <;> simp_all [Instr.width, nextPc, State.setPc, State.setReg,
        State.reg, State.setMem, State.setNZC, State.setNZCV, State.advanceIT, State.inITBlock, Ne.symm])
    all_goals
      first | subst t; simp [Ne.symm noLink]
            | obtain ⟨_, eq⟩ := acted; subst t; simp [Ne.symm noLink]
            | obtain ⟨_, eq⟩ := acted; subst t; simp
  · simp [exec, enabled] at acted

private theorem execLocalInside {prof : Profile} {base : Addr32} {hs : Array Halfword}
    {s t : State} {i : Instr} (valid : Safe i) (noLink : keepsLink i = true) (it : s.itState = 0)
    (localEdge : stays (hs.size * 2) (s.pc-base) i = true) (acted : exec prof i s = some t) :
    (dom base hs).mem t.pc ∧ t.reg Reg4.lr = s.reg Reg4.lr ∧ t.itState = 0 ∧ t.halted = s.halted := by
  obtain ⟨pc, link, clean, live⟩ := execLocalFacts valid noLink it acted
  have computed : (t.pc-base).toNat < hs.size * 2 := by
    have next (x : Addr32) : s.pc+x-base = s.pc-base+x := by bv_omega
    have far (x : Addr32) : s.pc+4#32+x-base = s.pc-base+4#32+x := by bv_omega
    rw [pc]
    cases valid with
    | cond =>
      rename_i cc off width
      simp only [stays, Bool.and_eq_true, decide_eq_true_eq] at localEdge
      by_cases h : condHolds cc s.flagN s.flagZ s.flagC s.flagV = true
      · simpa [nextPc, h, far, -BitVec.toNat_sub] using localEdge.1
      · simpa [nextPc, h, next, -BitVec.toNat_sub] using localEdge.2
    | branch =>
      simpa [stays, nextPc, far, -BitVec.toNat_sub] using localEdge
    | nop | immediate | addConst | addShifted | shiftByReg | shiftByImm | loadOffset | storeOffset =>
      simpa [stays, nextPc, next, -BitVec.toNat_sub] using localEdge
  refine ⟨?_, link, clean, live⟩
  simpa only [dom, NoCompiler.Machine.Dom.mem, List.any_cons, List.any_nil,
    Bool.or_false, decide_eq_true_eq] using computed

private theorem returnEffect (prof : Profile) (s : State) (clear : s.itState = 0)
    (thumb : (s.reg Reg4.lr).getLsbD 0 = true) (exc : (s.reg Reg4.lr).toNat < 0xF0000000)
    (feature : prof.allowsFeature returnInstr.feature = true) :
    exec prof returnInstr s = some (s.setPc (returnPc (s.reg Reg4.lr))) := by
  change prof.allowsFeature (Instr.bx Reg4.lr).feature = true at feature
  simp [exec, returnInstr, itIllegal, Instr.isBranch, State.inITBlock, clear, feature,
    spWriteGuard, bxWritePC, thumb, Nat.not_le_of_lt exc, State.setPc, State.advanceIT, returnPc]

private theorem returningStep {prof : Profile} {base : Addr32} {hs : Array Halfword} {s t : State}
    (even : (-base).getLsbD 0 = false) (checked : checkedReturns hs = true)
    (inside : (dom base hs).mem s.pc) (it : s.itState = 0)
    (thumb : (s.reg Reg4.lr).getLsbD 0 = true) (exc : (s.reg Reg4.lr).toNat < 0xF0000000)
    (one : Step prof ⟨base, hs⟩ .top s t) :
    (t.pc = returnPc (s.reg Reg4.lr) ∧ Step prof ⟨0, hs⟩ .top (shiftPc (-base) s) t) ∨
    (InD (dom base hs) t ∧ t.reg Reg4.lr = s.reg Reg4.lr ∧ t.itState = 0 ∧
      Step prof ⟨0, hs⟩ .top (shiftPc (-base) s) (shiftPc (-base) t)) := by
  have zero : base + -base = 0 := by bv_omega
  have toOffset : s.pc + -base = s.pc-base := by bv_omega
  cases one with
  | @exec i live di permitted acted =>
    have normalized := instrShift base (-base) hs s.pc even
    rw [zero, di] at normalized
    have qOffset : (s.pc-base).toNat < hs.size * 2 := by
      simpa [dom, NoCompiler.Machine.Dom.mem, -BitVec.toNat_sub] using inside
    have index : BitVec.ofNat 32 (s.pc-base).toNat = s.pc-base := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have verdict := List.all_eq_true.mp checked _ (List.mem_range.mpr qOffset)
    change ((⟨0,hs⟩ : Code).instr (BitVec.ofNat 32 (s.pc-base).toNat)).all
      (returningCheck (hs.size * 2) (BitVec.ofNat 32 (s.pc-base).toNat)) = true at verdict
    rw [index, ← toOffset, normalized] at verdict
    change returningCheck (hs.size * 2) (s.pc + -base) i = true at verdict
    rw [toOffset] at verdict
    rcases Bool.or_eq_true_iff.mp verdict with hret | regular
    · obtain ⟨⟨h⟩, _⟩ := Option.isSome_iff_exists.mp hret
      subst i
      have feature : prof.allowsFeature returnInstr.feature = true := by
        by_cases h : prof.allowsFeature returnInstr.feature = true
        · exact h
        · simp [exec, h] at acted
      have final := returnEffect prof s it thumb exc feature
      rw [final] at acted
      cases Option.some.inj acted
      refine .inl ⟨rfl, .exec live normalized ?_ ?_⟩
      · simpa [InstrOk, access, shiftPc, State.setPc, State.inITBlock, State.lastInITBlock,
          State.currentCond, returnInstr] using permitted
      · exact returnEffect prof _ it thumb exc feature
    · have both := Bool.and_eq_true_iff.mp regular
      obtain ⟨safeI, noLink⟩ := Bool.and_eq_true_iff.mp both.1
      obtain ⟨valid, _⟩ := Option.isSome_iff_exists.mp safeI
      obtain ⟨active, link, clear, alive⟩ := execLocalInside valid noLink it both.2 acted
      refine .inr ⟨⟨active, alive.trans live⟩, link, clear,
        .exec live normalized (allowed prof (-base) s valid permitted) ?_⟩
      rw [execShift prof _ s even valid, acted]
      rfl

private theorem returningRun {prof : Profile} {base : Addr32} {hs : Array Halfword} {s t : State}
    (even : (-base).getLsbD 0 = false) (checked : checkedReturns hs = true)
    (inside : InD (dom base hs) s) (it : s.itState = 0)
    (thumb : (s.reg Reg4.lr).getLsbD 0 = true) (exc : (s.reg Reg4.lr).toNat < 0xF0000000)
    (out : ¬ (dom base hs).mem (returnPc (s.reg Reg4.lr)))
    (outZero : ¬ (dom 0 hs).mem (returnPc (s.reg Reg4.lr)))
    (run : Run prof ⟨base, hs⟩ (dom base hs) s t) :
    Run prof ⟨0, hs⟩ (dom 0 hs) (shiftPc (-base) s) t := by
  have zero : base + -base = 0 := by bv_omega
  induction run with
  | done done => exact False.elim (done inside)
  | @step s u t active one tail transfer =>
    have activeZero : InD (dom 0 hs) (shiftPc (-base) s) :=
      zero ▸ (domShift base (-base) hs _).mpr active
    rcases returningStep even checked active.1 it thumb exc one with
      ⟨pc, step⟩ | ⟨next, link, clear, step⟩
    · cases tail with
      | done _ => exact .step activeZero step (.done fun active' => outZero (pc ▸ active'.1))
      | step active' _ _ => exact False.elim (out (pc ▸ active'.1))
    · exact .step activeZero step
        (transfer next clear (link ▸ thumb) (link ▸ exc) (link ▸ out) (link ▸ outZero))

theorem placedReturns {wl wr : Array Halfword} {pre : State → Prop} {obs : Obs}
    (prof : Profile) (base : Addr32) (even : (-base).getLsbD 0 = false)
    (okL : checkedReturns wl = true) (okR : checkedReturns wr = true)
    (nonemptyL : 0 < wl.size) (nonemptyR : 0 < wr.size)
    (canonical : PartialEquiv prof ⟨0, wl⟩ (dom 0 wl) 0 ⟨0, wr⟩ (dom 0 wr) 0 pre obs)
    (s l r : State) (entry : s.pc = base)
    (relEntry : RelEntry (dom 0 wl) (dom 0 wr) obs.zone (shiftPc (-base) s))
    (retL : ¬ (dom base wl).mem (returnPc (s.reg Reg4.lr)))
    (retR : ¬ (dom base wr).mem (returnPc (s.reg Reg4.lr)))
    (hp : pre (shiftPc (-base) s))
    (left : Run prof ⟨base, wl⟩ (dom base wl) s l)
    (right : Run prof ⟨base, wr⟩ (dom base wr) s r) : obs.Eq s l r := by
  have zero : base + -base = 0 := by bv_omega
  have pc0 : (shiftPc (-base) s).pc = 0 := by simp [shiftPc, State.setPc, entry, zero]
  have rightEntry : (shiftPc (-base) s).setPc 0 = shiftPc (-base) s := by
    simp [shiftPc, State.setPc, entry, zero]
  have insideL : (dom base wl).mem s.pc := by
    simp [dom, NoCompiler.Machine.Dom.mem, entry, nonemptyL, -BitVec.toNat_sub]
  have insideR : (dom base wr).mem s.pc := by
    simp [dom, NoCompiler.Machine.Dom.mem, entry, nonemptyR, -BitVec.toNat_sub]
  have l0 := returningRun even okL ⟨insideL, relEntry.live⟩ relEntry.itClear
    relEntry.lrThumb relEntry.lrNotExc retL relEntry.retL left
  have r0 := returningRun even okR ⟨insideR, relEntry.live⟩ relEntry.itClear
    relEntry.lrThumb relEntry.lrNotExc retR relEntry.retR right
  exact canonical (shiftPc (-base) s) l r ⟨pc0, relEntry, hp⟩ l0 (rightEntry.symm ▸ r0)

end NoCompiler.Deployment.Binding.ThumbCanonical
