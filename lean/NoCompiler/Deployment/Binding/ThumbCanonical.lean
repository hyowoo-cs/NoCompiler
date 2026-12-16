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

def safe : (i : Instr) → Option (Safe i)
  | .nop .. => some .nop
  | .b .. => some .branch
  | .bCond .. => some .cond
  | .movImm .. => some .immediate
  | _ => none

private theorem parityShift (a d : Addr32) (even : d.getLsbD 0 = false) :
    (a+d).getLsbD 0 = a.getLsbD 0 := by bv_decide

theorem execShift (prof : Profile) (d : Addr32) (s : State) {i : Instr}
    (even : d.getLsbD 0 = false) (ok : Safe i) :
    exec prof i (shiftPc d s) = (exec prof i s).map (shiftPc d) := by
  have low (q : Addr32) : (q+d)[0] = q[0] := parityShift q d even
  have swap (a b : Addr32) : a + d + b = a + b + d := by bv_omega
  cases ok <;>
    simp [exec, shiftPc, itIllegal, Instr.isBranch, spWriteGuard, Instr.width,
      State.setPc, State.advanceIT, State.inITBlock, State.lastInITBlock, State.currentCond, swap, low]
  all_goals
    repeat' (split <;> simp_all [State.setReg, State.setNZC, State.setPc, shiftPc, low])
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
    State.lastInITBlock, State.currentCond] using prior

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

end NoCompiler.Deployment.Binding.ThumbCanonical
