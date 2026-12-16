import NoCompiler.ISA.AArch64.Rel.Spec
import Arm64.Trusted.ISA.Decode
import Arm64.Trusted.ISA.Eval
import Std.Tactic.BVDecide

/-! Finished-run equivalence of the eight-pixel `pack_BGR` remainder
    at 0xa4f0c:0xa4f2c. The shifted LD4 produces blue in the first output
    register, and two FMOVs supply green and red. Both exit paths reach
    the same scalar remainder entry at 0xa4e14. -/
namespace GStreamer.PackBgrEight
open Arm64

private def step (s : State) (w : BitVec 32) : State :=
  match decode w with
  | some i => execInstWithSvc id i s
  | none => s.setStatus (.Exception "invalid instruction")

private def nonVector (s : State) : State := { s with vregs := VRegFile.empty }

private def src (s : State) := s.readReg64 (.gpr 14#5)
private def dst (s : State) := s.readReg64 (.gpr 13#5)

private def loadWord (right : Bool) : BitVec 32 := if right then 0x0cdf01d0 else 0x0cdf01c0
private def loadReg (right : Bool) : BitVec 5 := if right then 16 else 0
private def storeWord (right : Bool) : BitVec 32 := if right then 0x0c9f41b2 else 0x0c9f41a4
private def storeReg (right : Bool) : BitVec 5 := if right then 18 else 4

private def channel (s : State) (i : Nat) : BitVec 128 :=
  let read := fun offset => s.mem.readSimdSized .D64 (src s + offset)
  simdDeinterleaveReg false 0 4 i (read 0) (read 8) (read 16) (read 24)

private theorem loadDecoded (s : State) (right : Bool) :
    step s (loadWord right) =
      execInstWithSvc id (.simdLdStMulti true false 0 4 (.gpr 14#5) true 31 (loadReg right)) s := by
  cases right <;> rfl

private theorem storeDecoded (s : State) (right : Bool) :
    step s (storeWord right) =
      execInstWithSvc id (.simdLdStMulti false false 0 3 (.gpr 13#5) true 31 (storeReg right)) s := by
  cases right <;> rfl

private theorem loadStage (s : State) (right : Bool) (rd : s.mem.canRead (src s) 32 = true) :
    let i := loadReg right
    let t := (s.writeVReg128 i (channel s 0)).writeVReg128 (i + 1) (channel s 1)
    let u := (t.writeVReg128 (i + 2) (channel s 2)).writeVReg128 (i + 3) (channel s 3)
    step s (loadWord right) = (u.writeReg64 (.gpr 14#5) (src s + 32)).advancePC := by
  rw [loadDecoded]
  simp only [src] at rd
  simp (config := { ground := true }) [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ,
    SimdMemSize.bytes, channel, src, rd, BitVec.add_assoc]

private def storeChannels (s : State) (b g r : BitVec 128) : Memory :=
  simdStoreRegs .D64
    (simdInterleaveChunk false 0 3 0 (fun k => if k = 0 then b else if k = 1 then g else r))
    3 0 (dst s) s.mem

private theorem storeStage (s : State) (right : Bool) (wr : s.mem.canWrite (dst s) 24 = true) :
    let i := storeReg right
    let m := storeChannels s (s.readVReg128 i) (s.readVReg128 (i + 1)) (s.readVReg128 (i + 2))
    step s (storeWord right) = ((s.setMem m).writeReg64 (.gpr 13#5) (dst s + 24)).advancePC := by
  rw [storeDecoded]
  simp only [dst] at wr
  cases right <;>
    simp (config := { ground := true }) [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ,
      SimdMemSize.bytes, storeChannels, storeReg, dst, wr, simdStoreRegs, simdInterleaveChunk]

private def clip (v : BitVec 128) : BitVec 128 := (v.extractLsb' 0 64).zeroExtend 128

private theorem clippedBlue (s : State) : clip (channel s 2) = channel s 2 := by
  simp (config := { ground := true }) [clip, channel, simdDeinterleaveReg, getSimdLane]
  bv_decide

private theorem moves (s : State) :
    (step s 0x1e604044 = (s.writeVReg128 4 (clip (s.readVReg128 2))).advancePC) ∧
    (step s 0x1e604025 = (s.writeVReg128 5 (clip (s.readVReg128 1))).advancePC) ∧
    (step s 0x1e604006 = (s.writeVReg128 6 (clip (s.readVReg128 0))).advancePC) ∧
    (step s 0x1e604233 = (s.writeVReg128 19 (clip (s.readVReg128 17))).advancePC) ∧
    (step s 0x1e604214 = (s.writeVReg128 20 (clip (s.readVReg128 16))).advancePC) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def preStore (right : Bool) (s : State) : State :=
  let t := step (step s (loadWord right)) 0xb100218c
  if right then step (step t 0x1e604233) 0x1e604214
  else step (step (step t 0x1e604044) 0x1e604025) 0x1e604006

private def stored (right : Bool) (s : State) := step (preStore right s) (storeWord right)

private def branchWord (right : Bool) : BitVec 32 := if right then 0x54ffff61 else 0x54ffff41
private def exitWord (right : Bool) : BitVec 32 := if right then 0x17ffffbc else 0x17ffffbb

private def iterate (right : Bool) (s : State) :=
  let t := stored right s
  let b := step t (branchWord right)
  if t.pstate.z then step b (exitWord right) else b

private theorem countDecoded (s : State) :
    step s 0xb100218c =
      execInstWithSvc id (.addSubImm .W64 .ADDS (.gpr 12#5) (.gpr 12#5) 8 false) s := rfl

private theorem branchDecoded (s : State) (right : Bool) :
    step s (branchWord right) =
      execInstWithSvc id (.bCond .NE (if right then -20 else -24)) s := by
  cases right <;> rfl

private theorem exitDecoded (s : State) (right : Bool) :
    step s (exitWord right) =
      execInstWithSvc id (.b (if right then -272 else -276)) s := by
  cases right <;> rfl

private theorem preStoreFields (s : State) (right : Bool)
    (rd : s.mem.canRead (src s) 32 = true) :
    let t := preStore right s
    let i := storeReg right
    let u := (step s 0xb100218c).writeReg64 (.gpr 14#5) (src s + 32)
    t.readVReg128 i = clip (channel s 2) ∧
    t.readVReg128 (i + 1) = clip (channel s 1) ∧
    t.readVReg128 (i + 2) = clip (channel s 0) ∧
    dst t = dst s ∧ t.mem = s.mem ∧
    nonVector t = nonVector (u.setPC (s.pc + if right then 16 else 20)) := by
  cases right <;>
    simp only [preStore, loadStage _ _ rd, loadReg, storeReg, countDecoded, Bool.false_eq_true,
      ↓reduceIte, (moves _).1, (moves _).2.1, (moves _).2.2.1, (moves _).2.2.2.1,
      (moves _).2.2.2.2]
  all_goals simp (config := { ground := true }) [execInstWithSvc, evalAddSub, State.readVReg128,
    State.writeVReg128, VRegFile.read, VRegFile.write, State.advancePC, State.setPC, State.setPState,
    State.readReg64, State.readReg, State.writeReg64, State.writeReg, RegFile.read, RegFile.write,
    nonVector, src, dst, BitVec.add_assoc, clippedBlue s]
  all_goals
    funext i
    by_cases h : i = 12#5 <;> simp [h]

private def canonical (s : State) :=
  let u := (step s 0xb100218c).writeReg64 (.gpr 14#5) (src s + 32)
  let m := storeChannels s (clip (channel s 2)) (clip (channel s 1)) (clip (channel s 0))
  (u.setMem m).writeReg64 (.gpr 13#5) (dst s + 24)

private theorem storeFields (s : State) (right : Bool)
    (rd : s.mem.canRead (src s) 32 = true) (wr : s.mem.canWrite (dst s) 24 = true) :
    nonVector (stored right s) =
      nonVector ((canonical s).setPC (s.pc + if right then 20 else 24)) := by
  obtain ⟨b, g, r, addr, mem, state⟩ := preStoreFields s right rd
  have writable : (preStore right s).mem.canWrite (dst (preStore right s)) 24 = true := by
    rwa [addr, mem]
  unfold stored
  rw [storeStage _ _ writable]
  simp only [b, g, r, addr]
  have sameMem :
      storeChannels (preStore right s) (clip (channel s 2)) (clip (channel s 1)) (clip (channel s 0)) =
      storeChannels s (clip (channel s 2)) (clip (channel s 1)) (clip (channel s 0)) := by
    simp only [storeChannels, addr, mem]
  rw [sameMem]
  have eraseComm (u : State) (m : Memory) (a : BitVec 64) :
      nonVector (((u.setMem m).writeReg64 (.gpr 13#5) a).advancePC) =
      (((nonVector u).setMem m).writeReg64 (.gpr 13#5) a).advancePC := rfl
  rw [eraseComm, state]
  cases right <;> simp [canonical, State.advancePC, State.setPC, State.setMem,
    State.writeReg64, State.writeReg, nonVector, BitVec.add_assoc]

private theorem canonicalVectors (s : State) (v : VRegFile) :
    nonVector (canonical { s with vregs := v }) = nonVector (canonical s) := by
  simp only [canonical, countDecoded, execInstWithSvc, execAddSubImm]
  simp [src, dst, channel, storeChannels, State.readReg64, State.readReg,
    State.writeReg, State.writeReg64, State.setPState, State.advancePC, State.setPC,
    State.setMem, nonVector, evalAddSub]

private theorem exitState (t : State) (right : Bool) :
    (if t.pstate.z then step (step t (branchWord right)) (exitWord right)
      else step t (branchWord right)) =
      t.setPC (if t.pstate.z then t.pc + (if right then -268 else -272)
        else t.pc + (if right then -20 else -24)) := by
  cases right <;> cases h : t.pstate.z <;>
    simp [branchDecoded, exitDecoded, execInstWithSvc, ConditionHolds, h,
      State.advancePC, State.setPC, BitVec.add_assoc] <;> rfl

theorem iterationObs (s : State) (v : VRegFile)
    (rd : s.mem.canRead (src s) 32 = true) (wr : s.mem.canWrite (dst s) 24 = true) :
    nonVector (iterate false s) = nonVector (iterate true { s with vregs := v }) ∧
    ((iterate false s).pc = s.pc ∨ (iterate false s).pc = s.pc - 248) := by
  let sr := { s with vregs := v }
  have left := storeFields s false rd wr
  have right := storeFields sr true rd wr
  have lp := congrArg State.pc left
  change (stored false s).pc = s.pc + 24 at lp
  have rp := congrArg State.pc right
  change (stored true sr).pc = s.pc + 20 at rp
  have lz := congrArg (fun t : State => t.pstate.z) left
  change (stored false s).pstate.z = (canonical s).pstate.z at lz
  have rz := congrArg (fun t : State => t.pstate.z) right
  change (stored true sr).pstate.z = (canonical sr).pstate.z at rz
  have common := canonicalVectors s v
  have sameZ := congrArg (fun t : State => t.pstate.z) common
  change (canonical sr).pstate.z = (canonical s).pstate.z at sameZ
  unfold iterate
  rw [exitState, exitState]
  constructor
  · change (nonVector (stored false s)).setPC
      (if (stored false s).pstate.z then (stored false s).pc + (-272) else (stored false s).pc + (-24)) =
      (nonVector (stored true sr)).setPC
      (if (stored true sr).pstate.z then (stored true sr).pc + (-268) else (stored true sr).pc + (-20))
    rw [left, right, lp, rp, lz, rz, sameZ]
    change (nonVector (canonical s)).setPC _ = (nonVector (canonical sr)).setPC _
    rw [← common]
    apply congrArg (nonVector (canonical s)).setPC
    split <;> bv_omega
  · simp only [State.setPC, lp, Bool.false_eq_true, ↓reduceIte]
    split
    · right; bv_omega
    · left; bv_omega


open NoCompiler

private def entry : Word := 0xa4f0c
private def block : Dom := [(entry, 32)]
private def remainder : Word := 0xa4e14
private def wordsL : Array (BitVec 32) :=
  #[0x0cdf01c0, 0xb100218c, 0x1e604044, 0x1e604025, 0x1e604006, 0x0c9f41a4, 0x54ffff41, 0x17ffffbb]
private def wordsR : Array (BitVec 32) :=
  #[0x0cdf01d0, 0xb100218c, 0x1e604233, 0x1e604214, 0x0c9f41b2, 0x54ffff61, 0x17ffffbc, 0]
private def codeL : Code := ⟨entry, wordsL⟩
private def codeR : Code := ⟨entry, wordsR⟩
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
    (h : (step s (loadWord right)).status = .Running) :
    s.mem.canRead (src s) 32 = true ∧ (step s (loadWord right)).pc = s.pc + 4 := by
  cases read : s.mem.canRead (src s) 32
  · simp only [src] at read
    simp [loadDecoded, execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ,
      SimdMemSize.bytes, read, State.setStatus] at h
  · exact ⟨rfl, congrArg State.pc (loadStage s right read)⟩

private theorem storeLaw (s : State) (right : Bool)
    (h : (step s (storeWord right)).status = .Running) :
    s.mem.canWrite (dst s) 24 = true ∧ (step s (storeWord right)).pc = s.pc + 4 := by
  cases write : s.mem.canWrite (dst s) 24
  · simp only [dst] at write
    simp [storeDecoded, execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ,
      SimdMemSize.bytes, write, State.setStatus] at h
  · exact ⟨rfl, congrArg State.pc (storeStage s right write)⟩

private theorem countPC (s : State) : (step s 0xb100218c).pc = s.pc + 4 := rfl

set_option maxHeartbeats 800000 in
private theorem peelL {n : Nat} {s t : State} (pc : s.pc = entry)
    (live : s.status = .Running) (run : PathN codeL n s t) :
    ∃ k < n, PathN codeL k (iterate false s) t ∧
      (iterate false s).status = .Running ∧
      s.mem.canRead (src s) 32 = true ∧ s.mem.canWrite (dst s) 24 = true := by
  let s1 := step s 0x0cdf01c0
  obtain ⟨n1, len1, live1, run1⟩ :=
    peel (c := codeL) (a := 0xa4f0c) (w := 0x0cdf01c0) (i := .simdLdStMulti true false 0 4 (.gpr 14#5) true 31 0)
      pc (by decide) live (by decide) (by decide) (by intro u; rfl) (by decide) run
  change PathN codeL n1 s1 t at run1
  change s1.status = .Running at live1
  obtain ⟨rd, loadPc⟩ := loadLaw s false live1
  have pc1 : s1.pc = 0xa4f10 := by
    change (step s (loadWord false)).pc = _
    rw [loadPc, pc] <;> rfl
  let s2 := step s1 0xb100218c
  obtain ⟨n2, len2, live2, run2⟩ :=
    peel (c := codeL) (a := 0xa4f10) (w := 0xb100218c) (i := .addSubImm .W64 .ADDS (.gpr 12#5) (.gpr 12#5) 8 false)
      pc1 (by decide) live1 (by decide) (by decide) (by intro u; rfl) (by decide) run1
  change PathN codeL n2 s2 t at run2
  change s2.status = .Running at live2
  have pc2 : s2.pc = 0xa4f14 := by
    change (step s1 0xb100218c).pc = _
    rw [countPC, pc1] <;> rfl
  let s3 := step s2 0x1e604044
  obtain ⟨n3, len3, live3, run3⟩ :=
    peel (c := codeL) (a := 0xa4f14) (w := 0x1e604044) (i := .fpDataProc1 1 0 2 4)
      pc2 (by decide) live2 (by decide) (by decide) (by intro u; rfl) (by decide) run2
  change PathN codeL n3 s3 t at run3
  change s3.status = .Running at live3
  have pc3 : s3.pc = 0xa4f18 := by
    change s2.pc + 4 = _
    rw [pc2] <;> rfl
  let s4 := step s3 0x1e604025
  obtain ⟨n4, len4, live4, run4⟩ :=
    peel (c := codeL) (a := 0xa4f18) (w := 0x1e604025) (i := .fpDataProc1 1 0 1 5)
      pc3 (by decide) live3 (by decide) (by decide) (by intro u; rfl) (by decide) run3
  change PathN codeL n4 s4 t at run4
  change s4.status = .Running at live4
  have pc4 : s4.pc = 0xa4f1c := by
    change s3.pc + 4 = _
    rw [pc3] <;> rfl
  let s5 := step s4 0x1e604006
  obtain ⟨n5, len5, live5, run5⟩ :=
    peel (c := codeL) (a := 0xa4f1c) (w := 0x1e604006) (i := .fpDataProc1 1 0 0 6)
      pc4 (by decide) live4 (by decide) (by decide) (by intro u; rfl) (by decide) run4
  change PathN codeL n5 s5 t at run5
  change s5.status = .Running at live5
  have pc5 : s5.pc = 0xa4f20 := by
    change s4.pc + 4 = _
    rw [pc4] <;> rfl
  let s6 := step s5 0x0c9f41a4
  obtain ⟨n6, len6, live6, run6⟩ :=
    peel (c := codeL) (a := 0xa4f20) (w := 0x0c9f41a4) (i := .simdLdStMulti false false 0 3 (.gpr 13#5) true 31 4)
      pc5 (by decide) live5 (by decide) (by decide) (by intro u; rfl) (by decide) run5
  change PathN codeL n6 s6 t at run6
  change s6.status = .Running at live6
  obtain ⟨write, storePc⟩ := storeLaw s5 false live6
  have wr : s.mem.canWrite (dst s) 24 = true := by
    obtain ⟨_, _, _, addr, mem, _⟩ := preStoreFields s false rd
    change dst s5 = dst s at addr
    change s5.mem = s.mem at mem
    rwa [addr, mem] at write
  have pc6 : s6.pc = 0xa4f24 := by
    change (step s5 (storeWord false)).pc = _
    rw [storePc, pc5] <;> rfl
  let s7 := step s6 0x54ffff41
  obtain ⟨n7, len7, live7, run7⟩ :=
    peel (c := codeL) (a := 0xa4f24) (w := 0x54ffff41) (i := .bCond .NE (-24))
      pc6 (by decide) live6 (by decide) (by decide) (by intro u; rfl) (by decide) run6
  change PathN codeL n7 s7 t at run7
  change s7.status = .Running at live7
  by_cases z : s6.pstate.z = true
  · have fallthrough : s7.pc = 0xa4f28 := by
      change (step s6 (branchWord false)).pc = _
      rw [branchDecoded]
      simp only [execInstWithSvc, ConditionHolds, z, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, State.advancePC]
      rw [pc6] <;> rfl
    obtain ⟨k, len, ok, tail⟩ :=
      peel (c := codeL) (a := 0xa4f28) (w := 0x17ffffbb) (i := .b (-276))
        fallthrough (by decide) live7 (by decide) (by decide) (by intro u; rfl) (by decide) run7
    have eq : iterate false s = step s7 0x17ffffbb := by
      change (if s6.pstate.z then step s7 0x17ffffbb else s7) = _
      simp only [z, ↓reduceIte]
    exact ⟨k, by omega, by rwa [eq], by rwa [eq], rd, wr⟩
  · have eq : iterate false s = s7 := by
      change (if s6.pstate.z then step s7 0x17ffffbb else s7) = _
      exact if_neg z
    exact ⟨n7, by omega, by rwa [eq], by rwa [eq], rd, wr⟩

set_option maxHeartbeats 800000 in
private theorem peelR {n : Nat} {s t : State} (pc : s.pc = entry)
    (live : s.status = .Running) (run : PathN codeR n s t) :
    ∃ k < n, PathN codeR k (iterate true s) t ∧
      (iterate true s).status = .Running ∧
      s.mem.canRead (src s) 32 = true ∧ s.mem.canWrite (dst s) 24 = true := by
  let s1 := step s 0x0cdf01d0
  obtain ⟨n1, len1, live1, run1⟩ :=
    peel (c := codeR) (a := 0xa4f0c) (w := 0x0cdf01d0) (i := .simdLdStMulti true false 0 4 (.gpr 14#5) true 31 16)
      pc (by decide) live (by decide) (by decide) (by intro u; rfl) (by decide) run
  change PathN codeR n1 s1 t at run1
  change s1.status = .Running at live1
  obtain ⟨rd, loadPc⟩ := loadLaw s true live1
  have pc1 : s1.pc = 0xa4f10 := by
    change (step s (loadWord true)).pc = _
    rw [loadPc, pc] <;> rfl
  let s2 := step s1 0xb100218c
  obtain ⟨n2, len2, live2, run2⟩ :=
    peel (c := codeR) (a := 0xa4f10) (w := 0xb100218c) (i := .addSubImm .W64 .ADDS (.gpr 12#5) (.gpr 12#5) 8 false)
      pc1 (by decide) live1 (by decide) (by decide) (by intro u; rfl) (by decide) run1
  change PathN codeR n2 s2 t at run2
  change s2.status = .Running at live2
  have pc2 : s2.pc = 0xa4f14 := by
    change (step s1 0xb100218c).pc = _
    rw [countPC, pc1] <;> rfl
  let s3 := step s2 0x1e604233
  obtain ⟨n3, len3, live3, run3⟩ :=
    peel (c := codeR) (a := 0xa4f14) (w := 0x1e604233) (i := .fpDataProc1 1 0 17 19)
      pc2 (by decide) live2 (by decide) (by decide) (by intro u; rfl) (by decide) run2
  change PathN codeR n3 s3 t at run3
  change s3.status = .Running at live3
  have pc3 : s3.pc = 0xa4f18 := by
    change s2.pc + 4 = _
    rw [pc2] <;> rfl
  let s4 := step s3 0x1e604214
  obtain ⟨n4, len4, live4, run4⟩ :=
    peel (c := codeR) (a := 0xa4f18) (w := 0x1e604214) (i := .fpDataProc1 1 0 16 20)
      pc3 (by decide) live3 (by decide) (by decide) (by intro u; rfl) (by decide) run3
  change PathN codeR n4 s4 t at run4
  change s4.status = .Running at live4
  have pc4 : s4.pc = 0xa4f1c := by
    change s3.pc + 4 = _
    rw [pc3] <;> rfl
  let s5 := step s4 0x0c9f41b2
  obtain ⟨n5, len5, live5, run5⟩ :=
    peel (c := codeR) (a := 0xa4f1c) (w := 0x0c9f41b2) (i := .simdLdStMulti false false 0 3 (.gpr 13#5) true 31 18)
      pc4 (by decide) live4 (by decide) (by decide) (by intro u; rfl) (by decide) run4
  change PathN codeR n5 s5 t at run5
  change s5.status = .Running at live5
  obtain ⟨write, storePc⟩ := storeLaw s4 true live5
  have wr : s.mem.canWrite (dst s) 24 = true := by
    obtain ⟨_, _, _, addr, mem, _⟩ := preStoreFields s true rd
    change dst s4 = dst s at addr
    change s4.mem = s.mem at mem
    rwa [addr, mem] at write
  have pc5 : s5.pc = 0xa4f20 := by
    change (step s4 (storeWord true)).pc = _
    rw [storePc, pc4] <;> rfl
  let s6 := step s5 0x54ffff61
  obtain ⟨n6, len6, live6, run6⟩ :=
    peel (c := codeR) (a := 0xa4f20) (w := 0x54ffff61) (i := .bCond .NE (-20))
      pc5 (by decide) live5 (by decide) (by decide) (by intro u; rfl) (by decide) run5
  change PathN codeR n6 s6 t at run6
  change s6.status = .Running at live6
  by_cases z : s5.pstate.z = true
  · have fallthrough : s6.pc = 0xa4f24 := by
      change (step s5 (branchWord true)).pc = _
      rw [branchDecoded]
      simp only [execInstWithSvc, ConditionHolds, z, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, State.advancePC]
      rw [pc5] <;> rfl
    obtain ⟨k, len, ok, tail⟩ :=
      peel (c := codeR) (a := 0xa4f24) (w := 0x17ffffbc) (i := .b (-272))
        fallthrough (by decide) live6 (by decide) (by decide) (by intro u; rfl) (by decide) run6
    have eq : iterate true s = step s6 0x17ffffbc := by
      change (if s5.pstate.z then step s6 0x17ffffbc else s6) = _
      simp only [z, ↓reduceIte]
    exact ⟨k, by omega, by rwa [eq], by rwa [eq], rd, wr⟩
  · have eq : iterate true s = s6 := by
      change (if s5.pstate.z then step s6 0x17ffffbc else s6) = _
      exact if_neg z
    exact ⟨n6, by omega, by rwa [eq], by rwa [eq], rd, wr⟩


private theorem runRelation {n m : Nat} {l r lf rf : State}
    (lp : l.pc = entry) (rp : r.pc = entry)
    (ll : l.status = .Running) (rl : r.status = .Running)
    (same : nonVector l = nonVector r)
    (left : PathN codeL n l lf) (right : PathN codeR m r rf) :
    nonVector lf = nonVector rf := by
  induction n using Nat.strongRecOn generalizing m l r lf rf with
  | ind n ih =>
    obtain ⟨k, hk, ls, ll', read, write⟩ := peelL lp ll left
    obtain ⟨j, _, rs, rl', _, _⟩ := peelR rp rl right
    have replace : { l with vregs := r.vregs } = r := by
      have h := congrArg (fun s : State => { s with vregs := r.vregs }) same
      dsimp only [nonVector] at h
      cases r
      exact h
    obtain ⟨stepSame, nextPC⟩ := iterationObs l r.vregs read write
    rw [replace] at stepSame
    have alignPc := congrArg State.pc stepSame
    change (iterate false l).pc = (iterate true r).pc at alignPc
    rcases nextPC with again | exit
    · rw [lp] at again
      exact ih k hk again (alignPc.symm.trans again) ll' rl' stepSame ls rs
    · have lExit : (iterate false l).pc = remainder := by rw [exit, lp] <;> rfl
      have outside : ¬ block.mem remainder := by decide
      have lfin := ls.final (fun h => outside (lExit ▸ h.1))
      have rfin := rs.final (fun h => outside ((alignPc.symm.trans lExit) ▸ h.1))
      rw [lfin, rfin]
      exact stepSame

theorem partialEquiv :
    ISA.AArch64.Rel.PartialEquiv codeL block entry codeR block entry (fun _ => True)
      { outs := List.range 32 |>.filterMap (fun r => if hr : r < 32 then some ⟨r, hr⟩ else none)
        zone := 0 } := by
  intro s sl sr pre left right
  obtain ⟨nl, hl⟩ := Core.Run.toN left
  obtain ⟨nr, hr⟩ := Core.Run.toN right
  have atEntry : s.setPC entry = s := by
    rw [← pre.1]
    cases s
    rfl
  change PathN codeR nr (s.setPC entry) sr at hr
  rw [atEntry] at hr
  have final := runRelation pre.1 pre.1 pre.2.1.live pre.2.1.live rfl hl hr
  have pc := congrArg State.pc final
  have status := congrArg State.status final
  refine ⟨pc, status, ?_, ?_⟩
  · intro r _
    have same := congrArg (ISA.AArch64.reg · r) final
    exact same
  · intro a _
    have same := congrArg (ISA.AArch64.mem · a) final
    exact same

end GStreamer.PackBgrEight
