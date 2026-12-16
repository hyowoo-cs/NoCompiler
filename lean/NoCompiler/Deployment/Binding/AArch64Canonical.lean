import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.ISA.AArch64.Rel.Spec

/-! Place a canonical AArch64 relational proof of a register and branch region. -/
namespace NoCompiler.Deployment.Binding.AArch64Canonical
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel

inductive Safe : Arm64.Instr → Type
  | imm : Safe (.addSubImm w op rd rn imm shift)
  | shift : Safe (.logicalShift w op rd rn rm kind amount)
  | wide : Safe (.moveWide w op rd imm hw)
  | branch : Safe (.b off)
  | cond : Safe (.bCond cc off)
  | compare : Safe (.cbz w nonzero r off)
  | nop : Safe .nop

def safe : (i : Arm64.Instr) → Option (Safe i)
  | .addSubImm .. => some .imm
  | .logicalShift .. => some .shift
  | .moveWide .. => some .wide
  | .b .. => some .branch
  | .bCond .. => some .cond
  | .cbz .. => some .compare
  | .nop => some .nop
  | _ => none

def checkedWords (ws : Array (BitVec 32)) : Bool :=
  ws.all fun w => (Arm64.decode w).any fun i => (safe i).isSome

def shiftPc (d : Word) (s : Arm64.State) : Arm64.State :=
  s.setPC (s.pc + d)

private theorem readShift (d : Word) (s : Arm64.State) (w : Arm64.Width) (r : Arm64.Reg) :
    (shiftPc d s).readReg w r = s.readReg w r := by cases w <;> cases r <;> rfl

private theorem writeShift (d : Word) (s : Arm64.State) (w : Arm64.Width) (r : Arm64.Reg) (v : Word) :
    (shiftPc d s).writeReg w r v = shiftPc d (s.writeReg w r v) := by
  cases w <;> cases r <;> rfl

private theorem pstateShift (d : Word) (s : Arm64.State) :
    (shiftPc d s).pstate = s.pstate := rfl

private theorem flagShift (d : Word) (s : Arm64.State) (ps : Arm64.PState) :
    (shiftPc d s).setPState ps = shiftPc d (s.setPState ps) := rfl

private theorem advanceShift (d : Word) (s : Arm64.State) :
    (shiftPc d s).advancePC = shiftPc d s.advancePC := by
  unfold shiftPc Arm64.State.advancePC Arm64.State.setPC
  congr 1
  bv_omega

private theorem branchShift (d : Word) (s : Arm64.State) (off : Word) :
    (shiftPc d s).setPC ((shiftPc d s).pc + off) = shiftPc d (s.setPC (s.pc + off)) := by
  unfold shiftPc Arm64.State.setPC
  congr 1
  bv_omega

private theorem execShift (d : Word) (s : Arm64.State) {i : Arm64.Instr}
    (ok : Safe i) : exec i (shiftPc d s) = shiftPc d (exec i s) := by
  cases ok
  all_goals
    simp only [exec, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execMoveWide,
      Arm64.execLogicalShift, readShift, writeShift, pstateShift, flagShift,
      advanceShift, branchShift, apply_ite]
  all_goals split <;> first | rfl | simp_all only [advanceShift, ite_eq_left]
  all_goals split <;> first | rfl | trivial

private theorem allowed {i : Arm64.Instr} (ok : Safe i) (s : Arm64.State) :
    InstrOk .top i s := by
  cases ok <;> exact True.intro

private theorem wordSafe {base : Word} {ws : Array (BitVec 32)} {p : Word} {w : BitVec 32}
    (ok : checkedWords ws = true) (fetched : (⟨base, ws⟩ : Code).fetch p = some w) :
    ∃ i, Arm64.decode w = some i ∧ Nonempty (Safe i) := by
  unfold Code.fetch at fetched
  dsimp only at fetched
  split at fetched
  · have bounded : (p-base).toNat / 4 < ws.size := by
      by_cases h : (p-base).toNat / 4 < ws.size
      · exact h
      · rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at fetched
        contradiction
    have wit := Array.all_eq_true.mp ok _ bounded
    rw [Array.getElem?_eq_getElem bounded] at fetched
    rw [Option.some.inj fetched] at wit
    cases h : Arm64.decode w with
    | none => rw [h] at wit; contradiction
    | some i =>
      rw [h] at wit
      change (safe i).isSome = true at wit
      cases known : safe i with
      | none => rw [known] at wit; contradiction
      | some ok => exact ⟨i, rfl, ⟨ok⟩⟩
  · contradiction

private theorem fetchShift (base d : Word) (ws : Array (BitVec 32)) (p : Word) :
    (⟨base + d, ws⟩ : Code).fetch (p + d) = (⟨base, ws⟩ : Code).fetch p := by
  have diff : p + d - (base + d) = p - base := by bv_omega
  simp [Code.fetch, diff, -BitVec.toNat_sub]

private theorem stepShift {base d : Word} {ws : Array (BitVec 32)} {s t : Arm64.State}
    (ok : checkedWords ws = true) (step : Step ⟨base, ws⟩ .top s t) :
    Step ⟨base+d, ws⟩ .top (shiftPc d s) (shiftPc d t) := by
  have checkedAt (p : Word) :
      ∀ w, (⟨base,ws⟩ : Code).fetch p = some w →
        ∃ j, Arm64.decode w = some j ∧ Nonempty (Safe j) :=
    fun _ hf => wordSafe ok hf
  cases step with
  | @exec i live hdec perm running =>
    have valid : Nonempty (Safe i) := by
      unfold instrAt at hdec
      cases h : (⟨base, ws⟩ : Code).fetch s.pc with
      | none => simp [h] at hdec
      | some w =>
        obtain ⟨_, decoded, good⟩ := checkedAt s.pc w h
        rw [h] at hdec
        change Arm64.decode w = some i at hdec
        cases Option.some.inj (hdec.symm.trans decoded)
        exact good
    obtain ⟨valid⟩ := valid
    have rewritten := execShift d s valid
    have next : Step ⟨base+d, ws⟩ .top (shiftPc d s) (exec i (shiftPc d s)) := by
      refine .exec live ?_ (allowed valid _) ?_
      · change ((⟨base+d, ws⟩ : Code).fetch (s.pc+d)).bind Arm64.decode = some i
        rw [fetchShift]
        exact hdec
      · rw [rewritten]
        exact running
    exact rewritten ▸ next
  | @ext i live hdec perm running =>
    unfold extAt at hdec
    cases h : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => simp [h] at hdec
    | some w =>
      obtain ⟨j, decoded, _⟩ := checkedAt s.pc w h
      simp [h, decodeAll, decoded] at hdec
  | svc live hdec perm returned =>
    unfold instrAt at hdec
    cases h : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => simp [h] at hdec
    | some w =>
      obtain ⟨j, decoded, good⟩ := checkedAt s.pc w h
      rw [h] at hdec
      change Arm64.decode w = some (.system false 0#16) at hdec
      cases Option.some.inj (hdec.symm.trans decoded)
      obtain ⟨bad⟩ := good
      cases bad

def dom (base : Word) (ws : Array (BitVec 32)) : Dom := [(base, ws.size * 4)]

private theorem domShift (base d : Word) (ws : Array (BitVec 32)) (q : Arm64.State) :
    InD (dom (base+d) ws) (shiftPc d q) ↔ InD (dom base ws) q := by
  have diff : q.pc+d-(base+d) = q.pc-base := by bv_omega
  simp [InD, dom, shiftPc, Arm64.State.setPC, NoCompiler.Machine.Dom.mem, diff, -BitVec.toNat_sub]

theorem runShift {base d : Word} {ws : Array (BitVec 32)} {s t : Arm64.State}
    (ok : checkedWords ws = true) (run : Run ⟨base, ws⟩ (dom base ws) s t) :
    Run ⟨base+d, ws⟩ (dom (base+d) ws) (shiftPc d s) (shiftPc d t) := by
  induction run with
  | done done => exact .done fun inside => done ((domShift base d ws _).mp inside)
  | step active step _ tail =>
    exact .step ((domShift base d ws _).mpr active) (stepShift ok step) tail

/-- Transport the canonical checker result together with its entry and observation. -/
theorem placed {wl wr : Array (BitVec 32)} {pre : Arm64.State → Prop} {obs : Obs}
    (base : Word) (okL : checkedWords wl = true) (okR : checkedWords wr = true)
    (canonical : PartialEquiv ⟨0, wl⟩ (dom 0 wl) 0 ⟨0, wr⟩ (dom 0 wr) 0 pre obs)
    (s l r : Arm64.State) (entry : s.pc = base)
    (relEntry : RelEntry (dom 0 wl) (dom 0 wr) (shiftPc (-base) s))
    (hp : pre (shiftPc (-base) s))
    (left : Run ⟨base, wl⟩ (dom base wl) s l)
    (right : Run ⟨base, wr⟩ (dom base wr) s r) :
    obs.Eq s l r := by
  have zero : base + -base = 0 := by bv_omega
  have pc0 : (shiftPc (-base) s).pc = 0 := by simp [shiftPc, Arm64.State.setPC, entry, zero]
  have rightEntry : (shiftPc (-base) s).setPC 0 = shiftPc (-base) s := by
    simp [shiftPc, Arm64.State.setPC, entry, zero]
  have l0 := runShift (d := -base) okL left
  have r0 := runShift (d := -base) okR right
  rw [zero] at l0 r0
  have result := canonical _ _ _ ⟨pc0, relEntry, hp⟩ l0 (rightEntry.symm ▸ r0)
  obtain ⟨pc, status, regs, mem⟩ := result
  refine ⟨?_, status, regs, mem⟩
  change l.pc + -base = r.pc + -base at pc
  bv_omega

end NoCompiler.Deployment.Binding.AArch64Canonical
