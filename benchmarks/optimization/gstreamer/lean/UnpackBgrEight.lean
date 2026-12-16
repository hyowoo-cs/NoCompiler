import NoCompiler.ISA.AArch64.Rel.Spec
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

open NoCompiler

def head : Word := 0xa4d00
def block : Dom := [(head, 28)]
private def wordsL : Array (BitVec 32) :=
  #[0x0cdf41e4, 0xb10021ce, 0x1e6040c1, 0x1e6040a2, 0x1e604083, 0x0c9f01a0, 0x54ffff41]
private def wordsR : Array (BitVec 32) :=
  #[0x0cdf41e3, 0xb10021ce, 0x1e6040a1, 0x1e604082, 0x0c9f01a0, 0x54000040, 0x17fffffa]
def codeL : Code := ⟨head, wordsL⟩
def codeR : Code := ⟨head, wordsR⟩

private abbrev PathN (c : Code) :=
  Core.Run.N (ISA.AArch64.Step c Perm.top) (ISA.AArch64.InD block)

private theorem stepHere {c : Code} {a : Word} {s t : State} {w : BitVec 32} {i : Instr}
    (pc : s.pc = a) (fetch : c.fetch a = some w) (decoded : decode w = some i)
    (concrete : ∀ u, execInstWithSvc id i u = ISA.AArch64.exec i u)
    (ordinary : i ≠ .system false 0)
    (run : ISA.AArch64.Step c Perm.top s t) :
    t = step s w ∧ t.status = .Running := by
  have instr : ISA.AArch64.instrAt c s.pc = some i := by
    simp [ISA.AArch64.instrAt, pc, fetch, decoded]
  have ext : ISA.AArch64.extAt c s.pc = none := by
    simp [ISA.AArch64.extAt, ISA.AArch64.decodeAll, pc, fetch, decoded]
  cases run with
  | exec _ h _ live =>
    rw [instr] at h
    cases h
    exact ⟨by simp [step, decoded, concrete], live⟩
  | ext _ h _ _ => simp [ext] at h
  | svc _ h _ _ => rw [instr] at h; exact (ordinary (Option.some.inj h)).elim

private theorem peel {c : Code} {a : Word} {s t : State} {w : BitVec 32} {i : Instr} {n : Nat}
    (pc : s.pc = a) (member : block.mem a) (live : s.status = .Running)
    (fetch : c.fetch a = some w) (decoded : decode w = some i)
    (concrete : ∀ u, execInstWithSvc id i u = ISA.AArch64.exec i u)
    (ordinary : i ≠ .system false 0)
    (run : PathN c n s t) :
    ∃ k, n = k + 1 ∧ (step s w).status = .Running ∧ PathN c k (step s w) t := by
  cases run with
  | done outside => exact False.elim (outside ⟨pc ▸ member, live⟩)
  | step _ hs tail =>
    obtain ⟨rfl, live'⟩ := stepHere pc fetch decoded concrete ordinary hs
    exact ⟨_, rfl, live', tail⟩

private theorem loadLaw (s : State) (right : Bool)
    (live : (step s (if right then 0x0cdf41e3 else 0x0cdf41e4)).status = .Running) :
    s.mem.canRead (s.readReg64 (.gpr 15)) 24 = true ∧
      (step s (if right then 0x0cdf41e3 else 0x0cdf41e4)).pc = s.pc + 4 := by
  cases right <;>
    simp only [Bool.false_eq_true, ↓reduceIte, originalLoad, indexedLoad, execInstWithSvc,
      checkRegSPAligned, SimdMemSize.ofQ, SimdMemSize.bytes, Nat.reduceMul] at live ⊢ <;>
    by_cases read : s.mem.canRead (s.readReg64 (.gpr 15)) 24 = true <;>
    simp_all [State.setStatus, State.writeVReg128, State.writeReg64, State.advancePC, State.setPC]

private theorem storeLaw (s : State)
    (live : (step s 0x0c9f01a0).status = .Running) :
    s.mem.canWrite (s.readReg64 (.gpr 13)) 32 = true ∧ (step s 0x0c9f01a0).pc = s.pc + 4 := by
  simp only [storeWord, execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, SimdMemSize.bytes,
    Nat.reduceMul, ↓reduceIte] at live ⊢
  by_cases write : s.mem.canWrite (s.readReg64 (.gpr 13)) 32 = true <;>
    simp_all [State.setStatus, State.writeReg64, State.setMem, State.advancePC, State.setPC]

private theorem addPc (s : State) : (step s 0xb10021ce).pc = s.pc + 4 := by
  rw [sameAdd]
  simp [execInstWithSvc, State.advancePC, State.setPC, State.setPState, State.writeReg,
    State.writeReg64, evalAddSub]

private theorem preStoreAddress (s : State) (right : Bool)
    (rd : s.mem.canRead (s.readReg64 (.gpr 15)) 24 = true) :
    let t := if right then preStoreIndexed s else preStoreOriginal s
    t.mem = s.mem ∧ t.readReg64 (.gpr 13) = s.readReg64 (.gpr 13) := by
  simp [State.readReg64, RegFile.read] at rd
  cases right <;>
    simp only [Bool.false_eq_true, ↓reduceIte, preStoreOriginal, preStoreIndexed,
      List.foldl_cons, List.foldl_nil, originalLoad, indexedLoad, sameAdd, originalMove1,
      originalMove2, originalMove3, indexedMove1, indexedMove2] <;>
    simp (config := { ground := true }) [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, SimdMemSize.bytes,
      rd, State.readReg64, State.readReg, RegFile.read, RegFile.write, State.writeReg,
      State.writeReg64, State.setPState, State.advancePC, State.writeVReg64,
      State.writeVReg128, evalAddSub]


private theorem peelL {n : Nat} {s t : State}
    (pc : s.pc = head) (live : s.status = .Running) (run : PathN codeL n s t) :
    ∃ k < n, PathN codeL k (iterationOriginal s) t ∧
      (iterationOriginal s).status = .Running ∧
      ((iterationOriginal s).pc = head ∨ (iterationOriginal s).pc = 0xa4d1c) ∧
      s.mem.canRead (s.readReg64 (.gpr 15)) 24 = true ∧
      s.mem.canWrite (s.readReg64 (.gpr 13)) 32 = true := by
  obtain ⟨n1, len1, live1, run1⟩ :=
    peel (c := codeL) (a := 0xa4d00) (w := 0xcdf41e4) (i := .simdLdStMulti true false 0 3 (.gpr 15) true 31 4)
      pc (by decide) live (by decide) (by decide)
      (by intro u; rfl) (by decide) run
  obtain ⟨rd, loadPc⟩ := loadLaw s false live1
  have pc1 : (step s 0xcdf41e4).pc = 0xa4d04 := by
    rw [show (step s 0xcdf41e4).pc = s.pc + 4 from loadPc, pc] <;> rfl
  obtain ⟨n2, len2, live2, run2⟩ :=
    peel (c := codeL) (a := 0xa4d04) (w := 0xb10021ce) (i := .addSubImm .W64 .ADDS (.gpr 14) (.gpr 14) 8 false)
      pc1 (by decide) live1 (by decide) (by decide)
      (by intro u; rfl) (by decide) run1
  have pc2 : (step (step s 0xcdf41e4) 0xb10021ce).pc = 0xa4d08 := by
    rw [addPc, pc1] <;> rfl
  obtain ⟨n3, len3, live3, run3⟩ :=
    peel (c := codeL) (a := 0xa4d08) (w := 0x1e6040c1) (i := .fpDataProc1 1 0 6 1)
      pc2 (by decide) live2 (by decide) (by decide)
      (by intro u; rfl) (by decide) run2
  have pc3 : (step (step (step s 0xcdf41e4) 0xb10021ce) 0x1e6040c1).pc = 0xa4d0c := by
    rw [originalMove1]
    simp only [State.advancePC, State.setPC, State.writeVReg64, State.writeVReg128]
    rw [pc2] <;> rfl
  obtain ⟨n4, len4, live4, run4⟩ :=
    peel (c := codeL) (a := 0xa4d0c) (w := 0x1e6040a2) (i := .fpDataProc1 1 0 5 2)
      pc3 (by decide) live3 (by decide) (by decide)
      (by intro u; rfl) (by decide) run3
  have pc4 : (step (step (step (step s 0xcdf41e4) 0xb10021ce) 0x1e6040c1) 0x1e6040a2).pc = 0xa4d10 := by
    rw [originalMove2]
    simp only [State.advancePC, State.setPC, State.writeVReg64, State.writeVReg128]
    rw [pc3] <;> rfl
  obtain ⟨n5, len5, live5, run5⟩ :=
    peel (c := codeL) (a := 0xa4d10) (w := 0x1e604083) (i := .fpDataProc1 1 0 4 3)
      pc4 (by decide) live4 (by decide) (by decide)
      (by intro u; rfl) (by decide) run4
  have pc5 : (step (step (step (step (step s 0xcdf41e4) 0xb10021ce) 0x1e6040c1) 0x1e6040a2) 0x1e604083).pc = 0xa4d14 := by
    rw [originalMove3]
    simp only [State.advancePC, State.setPC, State.writeVReg64, State.writeVReg128]
    rw [pc4] <;> rfl
  obtain ⟨n6, len6, live6, run6⟩ :=
    peel (c := codeL) (a := 0xa4d14) (w := 0xc9f01a0) (i := .simdLdStMulti false false 0 4 (.gpr 13) true 31 0)
      pc5 (by decide) live5 (by decide) (by decide)
      (by intro u; rfl) (by decide) run5
  obtain ⟨wr', storePc⟩ := storeLaw (step (step (step (step (step s 0xcdf41e4) 0xb10021ce) 0x1e6040c1) 0x1e6040a2) 0x1e604083) live6
  have wp := preStoreAddress s false rd
  change (preStoreOriginal s).mem.canWrite ((preStoreOriginal s).readReg64 (.gpr 13)) 32 = true at wr'
  have wr : s.mem.canWrite (s.readReg64 (.gpr 13)) 32 = true := by
    rw [← wp.1, ← wp.2]; exact wr'
  have pc6 : (step (step (step (step (step (step s 0xcdf41e4) 0xb10021ce) 0x1e6040c1) 0x1e6040a2) 0x1e604083) 0xc9f01a0).pc = 0xa4d18 := by
    rw [storePc, pc5] <;> rfl
  obtain ⟨n7, len7, live7, run7⟩ :=
    peel (c := codeL) (a := 0xa4d18) (w := 0x54ffff41) (i := .bCond .NE (-24))
      pc6 (by decide) live6 (by decide) (by decide)
      (by intro u; rfl) (by decide) run6
  have endpoint : (iterationOriginal s).pc = head ∨ (iterationOriginal s).pc = 0xa4d1c := by
    change (step (step (step (step (step (step (step s 0xcdf41e4) 0xb10021ce) 0x1e6040c1) 0x1e6040a2) 0x1e604083) 0xc9f01a0) 0x54ffff41).pc = head ∨ (step (step (step (step (step (step (step s 0xcdf41e4) 0xb10021ce) 0x1e6040c1) 0x1e6040a2) 0x1e604083) 0xc9f01a0) 0x54ffff41).pc = 0xa4d1c
    rw [originalBranch]
    simp only [execInstWithSvc]
    split
    · left; simp only [State.setPC]; rw [pc6]; rfl
    · right; simp only [State.advancePC, State.setPC]; rw [pc6]; rfl
  exact ⟨n7, by omega, run7, live7, endpoint, rd, wr⟩

private theorem indexedFallthrough (s : State) (z : s.pstate.z ≠ true) :
    (step s 0x54000040).pc = s.pc + 4 := by
  rw [indexedBranch]
  cases hz : s.pstate.z
  · simp [execInstWithSvc, ConditionHolds, hz, State.advancePC, State.setPC]
  · exact False.elim (z hz)

private theorem peelR {n : Nat} {s t : State}
    (pc : s.pc = head) (live : s.status = .Running) (run : PathN codeR n s t) :
    ∃ k < n, PathN codeR k (iterationIndexed s) t ∧
      (iterationIndexed s).status = .Running ∧
      ((iterationIndexed s).pc = head ∨ (iterationIndexed s).pc = 0xa4d1c) ∧
      s.mem.canRead (s.readReg64 (.gpr 15)) 24 = true ∧
      s.mem.canWrite (s.readReg64 (.gpr 13)) 32 = true := by
  obtain ⟨n1, len1, live1, run1⟩ :=
    peel (c := codeR) (a := 0xa4d00) (w := 0xcdf41e3) (i := .simdLdStMulti true false 0 3 (.gpr 15) true 31 3)
      pc (by decide) live (by decide) (by decide)
      (by intro u; rfl) (by decide) run
  obtain ⟨rd, loadPc⟩ := loadLaw s true live1
  have pc1 : (step s 0xcdf41e3).pc = 0xa4d04 := by
    rw [show (step s 0xcdf41e3).pc = s.pc + 4 from loadPc, pc] <;> rfl
  obtain ⟨n2, len2, live2, run2⟩ :=
    peel (c := codeR) (a := 0xa4d04) (w := 0xb10021ce) (i := .addSubImm .W64 .ADDS (.gpr 14) (.gpr 14) 8 false)
      pc1 (by decide) live1 (by decide) (by decide)
      (by intro u; rfl) (by decide) run1
  have pc2 : (step (step s 0xcdf41e3) 0xb10021ce).pc = 0xa4d08 := by
    rw [addPc, pc1] <;> rfl
  obtain ⟨n3, len3, live3, run3⟩ :=
    peel (c := codeR) (a := 0xa4d08) (w := 0x1e6040a1) (i := .fpDataProc1 1 0 5 1)
      pc2 (by decide) live2 (by decide) (by decide)
      (by intro u; rfl) (by decide) run2
  have pc3 : (step (step (step s 0xcdf41e3) 0xb10021ce) 0x1e6040a1).pc = 0xa4d0c := by
    rw [indexedMove1]
    simp only [State.advancePC, State.setPC, State.writeVReg64, State.writeVReg128]
    rw [pc2] <;> rfl
  obtain ⟨n4, len4, live4, run4⟩ :=
    peel (c := codeR) (a := 0xa4d0c) (w := 0x1e604082) (i := .fpDataProc1 1 0 4 2)
      pc3 (by decide) live3 (by decide) (by decide)
      (by intro u; rfl) (by decide) run3
  have pc4 : (step (step (step (step s 0xcdf41e3) 0xb10021ce) 0x1e6040a1) 0x1e604082).pc = 0xa4d10 := by
    rw [indexedMove2]
    simp only [State.advancePC, State.setPC, State.writeVReg64, State.writeVReg128]
    rw [pc3] <;> rfl
  obtain ⟨n5, len5, live5, run5⟩ :=
    peel (c := codeR) (a := 0xa4d10) (w := 0xc9f01a0) (i := .simdLdStMulti false false 0 4 (.gpr 13) true 31 0)
      pc4 (by decide) live4 (by decide) (by decide)
      (by intro u; rfl) (by decide) run4
  obtain ⟨wr', storePc⟩ := storeLaw (step (step (step (step s 0xcdf41e3) 0xb10021ce) 0x1e6040a1) 0x1e604082) live5
  have wp := preStoreAddress s true rd
  change (preStoreIndexed s).mem.canWrite ((preStoreIndexed s).readReg64 (.gpr 13)) 32 = true at wr'
  have wr : s.mem.canWrite (s.readReg64 (.gpr 13)) 32 = true := by
    rw [← wp.1, ← wp.2]; exact wr'
  have pc5 : (step (step (step (step (step s 0xcdf41e3) 0xb10021ce) 0x1e6040a1) 0x1e604082) 0xc9f01a0).pc = 0xa4d14 := by
    rw [storePc, pc4] <;> rfl
  obtain ⟨n6, len6, live6, run6⟩ :=
    peel (c := codeR) (a := 0xa4d14) (w := 0x54000040) (i := .bCond .EQ 8)
      pc5 (by decide) live5 (by decide) (by decide)
      (by intro u; rfl) (by decide) run5
  by_cases z : (step (step (step (step (step s 0xcdf41e3) 0xb10021ce) 0x1e6040a1) 0x1e604082) 0xc9f01a0).pstate.z = true
  · have out : (step (step (step (step (step (step s 0xcdf41e3) 0xb10021ce) 0x1e6040a1) 0x1e604082) 0xc9f01a0) 0x54000040).pc = 0xa4d1c := by
      rw [indexedBranch]
      simp only [execInstWithSvc, ConditionHolds, z, ↓reduceIte, State.setPC]
      rw [pc5] <;> rfl
    have eq : iterationIndexed s = step (step (step (step (step (step s 0xcdf41e3) 0xb10021ce) 0x1e6040a1) 0x1e604082) 0xc9f01a0) 0x54000040 := by
      unfold iterationIndexed preStoreIndexed
      simp only [List.foldl_cons, List.foldl_nil, z, ↓reduceIte, Bool.false_eq_true]
    exact ⟨n6, by omega, by rwa [eq], by rwa [eq], .inr (by simpa only [eq] using out), rd, wr⟩
  · have pc6 : (step (step (step (step (step (step s 0xcdf41e3) 0xb10021ce) 0x1e6040a1) 0x1e604082) 0xc9f01a0) 0x54000040).pc = 0xa4d18 := by
      rw [indexedFallthrough _ z, pc5] <;> rfl
    obtain ⟨n7, len7, live7, run7⟩ :=
      peel (c := codeR) (a := 0xa4d18) (w := 0x17fffffa) (i := .b (-24))
        pc6 (by decide) live6 (by decide) (by decide) (by intro u; rfl) (by decide) run6
    have out : (step (step (step (step (step (step (step s 0xcdf41e3) 0xb10021ce) 0x1e6040a1) 0x1e604082) 0xc9f01a0) 0x54000040) 0x17fffffa).pc = head := by
      rw [loopBack]
      simp only [execInstWithSvc, State.setPC]
      rw [pc6] <;> rfl
    have eq : iterationIndexed s = step (step (step (step (step (step (step s 0xcdf41e3) 0xb10021ce) 0x1e6040a1) 0x1e604082) 0xc9f01a0) 0x54000040) 0x17fffffa := by
      unfold iterationIndexed preStoreIndexed
      simp only [List.foldl_cons, List.foldl_nil, z, ↓reduceIte, Bool.false_eq_true]
    exact ⟨n7, by omega, by rwa [eq], by rwa [eq], .inl (by simpa only [eq] using out), rd, wr⟩

private theorem runRelation {n m : Nat} {l r lf rf : State}
    (lp : l.pc = head) (rp : r.pc = head)
    (ll : l.status = .Running) (rl : r.status = .Running)
    (hr : keepAlpha l = keepAlpha r)
    (left : PathN codeL n l lf) (right : PathN codeR m r rf) :
    keepAlpha lf = keepAlpha rf := by
  induction n using Nat.strongRecOn generalizing m l r lf rf with
  | ind n ih =>
    obtain ⟨k, hk, ls, ll', lend, rd, wr⟩ := peelL lp ll left
    obtain ⟨j, _, rs, rl', _, _, _⟩ := peelR rp rl right
    have ha : r.vregs.read 0#5 = l.vregs.read 0#5 := by
      have h := congrArg (fun s : State => s.readVReg128 0#5) hr.symm
      simpa [keepAlpha, State.readVReg128, VRegFile.read, VRegFile.write] using h
    have replace : { l with vregs := r.vregs } = r := by
      have h := congrArg (fun s : State => { s with vregs := r.vregs }) hr
      dsimp only [keepAlpha] at h
      cases r
      exact h
    have advanced : keepAlpha (iterationOriginal l) = keepAlpha (iterationIndexed r) := by
      have h := iterationObservations l r.vregs ha rd wr
      simpa [replace] using h
    have alignPc := congrArg State.pc advanced
    dsimp only [keepAlpha] at alignPc
    rcases lend with again | exit
    · exact ih k hk again (alignPc.symm.trans again) ll' rl' advanced ls rs
    · have outside : ¬ block.mem 0xa4d1c := by decide
      have lfin := ls.final (fun h => outside (exit ▸ h.1))
      have rfin := rs.final (fun h => outside ((alignPc.symm.trans exit) ▸ h.1))
      rw [lfin, rfin]
      exact advanced

/-- Equivalence of all finished runs of the two machine-code slices. -/
theorem partialEquiv :
    ISA.AArch64.Rel.PartialEquiv codeL block head codeR block head (fun _ => True)
      { outs := List.range 32 |>.filterMap (fun r => if hr : r < 32 then some ⟨r, hr⟩ else none)
        zone := 0 } := by
  intro s sl sr pre left right
  obtain ⟨nl, hl⟩ := Core.Run.toN left
  obtain ⟨nr, hr⟩ := Core.Run.toN right
  have entry : s.setPC head = s := by
    rw [← pre.1]
    cases s
    rfl
  change PathN codeR nr (s.setPC head) sr at hr
  rw [entry] at hr
  have final := runRelation pre.1 pre.1 pre.2.1.live pre.2.1.live rfl hl hr
  have samePc := congrArg State.pc final
  have sameStatus := congrArg State.status final
  refine ⟨samePc, sameStatus, ?_, ?_⟩
  · intro r _
    have h := congrArg (ISA.AArch64.reg · r) final
    exact h
  · intro a _
    have h := congrArg (ISA.AArch64.mem · a) final
    exact h

end GStreamer.UnpackBgrEight
