import Arm64.Trusted.ISA.Decode
import Arm64.Trusted.ISA.Eval
import Std.Tactic.BVDecide

/-! The original and patched words of the eight-pixel `unpack_BGR` loop at
    `0xa4d00:0xa4d1c` in GStreamer 1.28.10. Each iteration loads 24 BGR bytes
    and stores 32 ARGB bytes. The patched LD3 puts the blue channel in the
    final vector register, allowing its FMOV to be removed. -/

namespace GStreamer.UnpackBgrEight
open Arm64

private def step (s : State) (w : BitVec 32) : State :=
  match Arm64.decode w with
  | some i => execInstWithSvc id i s
  | none => s.setStatus (.Exception "invalid instruction")

private def preStoreOriginal (s : State) : State :=
  [0x0cdf41e4, 0xb10021ce, 0x1e6040c1, 0x1e6040a2, 0x1e604083].foldl step s

private def preStoreIndexed (s : State) : State :=
  [0x0cdf41e3, 0xb10021ce, 0x1e6040a1, 0x1e604082].foldl step s

private theorem originalLoad (s : State) :
    step s 0x0cdf41e4 =
      execInstWithSvc id (.simdLdStMulti true false 0 3 (.gpr 15) true 31 4) s := by rfl

private theorem indexedLoad (s : State) :
    step s 0x0cdf41e3 =
      execInstWithSvc id (.simdLdStMulti true false 0 3 (.gpr 15) true 31 3) s := by rfl

private theorem sameAdd (s : State) :
    step s 0xb10021ce =
      execInstWithSvc id (.addSubImm .W64 .ADDS (.gpr 14) (.gpr 14) 8 false) s := by rfl

private theorem originalMove1 (s : State) :
    step s 0x1e6040c1 = (s.writeVReg64 1 (s.readVReg64 6)).advancePC := by rfl

private theorem originalMove2 (s : State) :
    step s 0x1e6040a2 = (s.writeVReg64 2 (s.readVReg64 5)).advancePC := by rfl

private theorem originalMove3 (s : State) :
    step s 0x1e604083 = (s.writeVReg64 3 (s.readVReg64 4)).advancePC := by rfl

private theorem indexedMove1 (s : State) :
    step s 0x1e6040a1 = (s.writeVReg64 1 (s.readVReg64 5)).advancePC := by rfl

private theorem indexedMove2 (s : State) :
    step s 0x1e604082 = (s.writeVReg64 2 (s.readVReg64 4)).advancePC := by rfl

private theorem storeWord (s : State) :
    step s 0x0c9f01a0 =
      execInstWithSvc id (.simdLdStMulti false false 0 4 (.gpr 13) true 31 0) s := by rfl

private theorem deinterleaveFits (a b c : BitVec 128) :
    ((simdDeinterleaveReg false 0#2 3 0 a b c 0#128).setWidth 64).setWidth 128 =
      simdDeinterleaveReg false 0#2 3 0 a b c 0#128 := by
  simp (config := { ground := true }) [simdDeinterleaveReg, getSimdLane]
  bv_decide

theorem bodyMemory (s : State) (rightVectors : VRegFile)
    (alpha : rightVectors.read 0#5 = s.vregs.read 0#5)
    (rd : s.mem.canRead (s.readReg64 (.gpr 15)) 24 = true)
    (wr : s.mem.canWrite (s.readReg64 (.gpr 13)) 32 = true) :
    (step (preStoreOriginal s) 0x0c9f01a0).mem =
      (step (preStoreIndexed { s with vregs := rightVectors }) 0x0c9f01a0).mem := by
  simp only [VRegFile.read] at alpha
  simp [State.readReg64, RegFile.read] at rd wr
  simp only [preStoreOriginal, preStoreIndexed, List.foldl_cons, List.foldl_nil,
    originalLoad, indexedLoad, sameAdd, originalMove1, originalMove2, originalMove3,
    indexedMove1, indexedMove2, storeWord]
  simp (config := { ground := true }) [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ,
    SimdMemSize.bytes, rd, wr, State.writeReg64, State.readReg64, State.writeReg,
    State.writeVReg128, State.readVReg128, State.writeVReg64, State.readVReg64,
    State.advancePC, State.setPState, State.readReg, evalAddSub, RegFile.read, RegFile.write,
    VRegFile.read, VRegFile.write, simdStoreRegs, simdInterleaveChunk, State.setMem]
  simp only [deinterleaveFits, alpha]

def iterationOriginal (s : State) : State :=
  step (step (preStoreOriginal s) 0x0c9f01a0) 0x54ffff41

def iterationIndexed (s : State) : State :=
  let st := step (preStoreIndexed s) 0x0c9f01a0
  let br := step st 0x54000040
  if st.pstate.z then br else step br 0x17fffffa

private theorem originalBranch (s : State) :
    step s 0x54ffff41 = execInstWithSvc id (.bCond .NE (-24)) s := by rfl

private theorem indexedBranch (s : State) :
    step s 0x54000040 = execInstWithSvc id (.bCond .EQ 8) s := by rfl

private theorem loopBack (s : State) :
    step s 0x17fffffa = execInstWithSvc id (.b (-24)) s := by rfl

/-- Observations include all state except scratch vector registers. The alpha
    register remains live across the back edge. -/
def keepAlpha (s : State) : State :=
  { s with vregs := VRegFile.empty.write 0#5 (s.readVReg128 0#5) }

theorem iterationObservations (s : State) (rightVectors : VRegFile)
    (alpha : rightVectors.read 0#5 = s.vregs.read 0#5)
    (rd : s.mem.canRead (s.readReg64 (.gpr 15)) 24 = true)
    (wr : s.mem.canWrite (s.readReg64 (.gpr 13)) 32 = true) :
    let l := iterationOriginal s
    let r := iterationIndexed { s with vregs := rightVectors }
    keepAlpha l = keepAlpha r := by
  simp only [iterationOriginal, iterationIndexed, originalBranch, indexedBranch, loopBack]
  have m := bodyMemory s rightVectors alpha rd wr
  simp only [execInstWithSvc, State.advancePC, State.setPC]
  simp [State.readReg64, RegFile.read] at rd wr
  simp only [preStoreOriginal, preStoreIndexed, List.foldl_cons, List.foldl_nil,
    originalLoad, indexedLoad, sameAdd, originalMove1, originalMove2, originalMove3,
    indexedMove1, indexedMove2, storeWord] at *
  simp (config := { ground := true }) [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ,
    SimdMemSize.bytes, rd, wr, State.writeReg64, State.readReg64, State.writeReg,
    State.writeVReg128, State.readVReg128, State.writeVReg64, State.readVReg64,
    State.advancePC, State.setPState, State.readReg, evalAddSub, RegFile.read,
    RegFile.write, VRegFile.read, VRegFile.write, State.setMem] at *
  cases hz : (AddWithCarry64 (s.regs.regs 14) 8 false).snd.z <;>
    simp_all [keepAlpha, State.readVReg128, VRegFile.read, VRegFile.write,
      ConditionHolds, BitVec.add_assoc]

/-- Invoke at most `n` iterations and stop when the branch leaves the loop head. -/
def runIterations (run : State → State) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let t := run s
    if t.pc = s.pc then runIterations run n t else t

/-- Every executed iteration on the original side has readable input and
    writable output over its actual machine addresses. -/
def permittedIterations : Nat → State → Prop
  | 0, _ => True
  | n + 1, s =>
    s.mem.canRead (s.readReg64 (.gpr 15)) 24 = true ∧
    s.mem.canWrite (s.readReg64 (.gpr 13)) 32 = true ∧
    let t := iterationOriginal s
    t.pc = s.pc → permittedIterations n t

theorem loopObservations (n : Nat) (l r : State)
    (agree : keepAlpha l = keepAlpha r) (safe : permittedIterations n l) :
    keepAlpha (runIterations iterationOriginal n l) =
      keepAlpha (runIterations iterationIndexed n r) := by
  induction n generalizing l r with
  | zero => exact agree
  | succ n ih =>
    obtain ⟨rd, wr, nextSafe⟩ := safe
    have alpha : r.vregs.read 0#5 = l.vregs.read 0#5 := by
      have := congrArg (fun s : State => s.readVReg128 0#5) agree.symm
      simpa [keepAlpha, State.readVReg128, VRegFile.read, VRegFile.write] using this
    have related := congrArg (fun s : State => { s with vregs := r.vregs }) agree
    have stepAgree : keepAlpha (iterationOriginal l) = keepAlpha (iterationIndexed r) := by
      simpa [keepAlpha] using (iterationObservations l r.vregs alpha rd wr).trans
        (congrArg (fun s => keepAlpha (iterationIndexed s)) related)
    have entryPc := congrArg State.pc agree
    have stepPc := congrArg State.pc stepAgree
    dsimp only [keepAlpha] at entryPc stepPc
    unfold runIterations
    by_cases again : (iterationOriginal l).pc = l.pc
    · have againR : (iterationIndexed r).pc = r.pc := stepPc.symm.trans (again.trans entryPc)
      simp only [again, againR, ↓reduceIte]
      exact ih _ _ stepAgree (nextSafe again)
    · have stopR : (iterationIndexed r).pc ≠ r.pc := fun h =>
        again (stepPc.trans (h.trans entryPc.symm))
      simp only [again, stopR, ↓reduceIte]
      exact stepAgree

end GStreamer.UnpackBgrEight
