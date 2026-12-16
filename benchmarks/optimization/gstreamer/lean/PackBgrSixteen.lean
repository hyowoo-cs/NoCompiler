import NoCompiler.ISA.AArch64.Rel.Spec
import Arm64.Trusted.ISA.Eval
import Arm64.Trusted.ISA.Decode
import Std.Tactic.BVDecide

/-! Finished-run equivalence of the sixteen-pixel GStreamer `pack_BGR` slice.
    Both versions read at x14 = source + 1 and advance by 64 bytes. The six
    table masks are live at entry because the preceding setup loads them.
    The slice compares the complete non-vector state and preserves the
    original masks on the loop back edge. -/
namespace GStreamer.PackBgrSixteen
open Arm64

private def tbl2 (lo hi indices : BitVec 128) : BitVec 128 :=
  (List.range 16).foldl (fun out lane =>
    let i := (getSimdLane indices 8 lane).toNat
    let value := if i < 16 then getSimdLane lo 8 i
      else if i < 32 then getSimdLane hi 8 (i - 16)
      else 0
    out ||| (value <<< (8 * lane))) 0

private def mergeHalves (lo hi : BitVec 128) : BitVec 128 :=
  hi.extractLsb' 64 64 ++ lo.extractLsb' 0 64

private def shiftedChannel (a b c d lo hi : BitVec 128) : BitVec 128 :=
  mergeHalves (tbl2 a b lo) (tbl2 c d hi)

private theorem shiftedRed (a b c d : BitVec 128) :
    shiftedChannel a b c d 0xffffffffffffffff1c1814100c080400#128
      0x1c1814100c080400ffffffffffffffff#128 = simdDeinterleaveReg true 0 4 0 a b c d := by
  simp (config := { ground := true }) [shiftedChannel, mergeHalves, tbl2, simdDeinterleaveReg, getSimdLane]
  bv_decide

private theorem shiftedGreen (a b c d : BitVec 128) :
    shiftedChannel a b c d 0xffffffffffffffff1d1915110d090501#128
      0x1d1915110d090501ffffffffffffffff#128 = simdDeinterleaveReg true 0 4 1 a b c d := by
  simp (config := { ground := true }) [shiftedChannel, mergeHalves, tbl2, simdDeinterleaveReg, getSimdLane]
  bv_decide

private theorem shiftedBlue (a b c d : BitVec 128) :
    shiftedChannel a b c d 0xffffffffffffffff1e1a16120e0a0602#128
      0x1e1a16120e0a0602ffffffffffffffff#128 = simdDeinterleaveReg true 0 4 2 a b c d := by
  simp (config := { ground := true }) [shiftedChannel, mergeHalves, tbl2, simdDeinterleaveReg, getSimdLane]
  bv_decide


private def step (s : State) (w : BitVec 32) : State :=
  match Arm64.decode w with
  | some i => execInstWithSvc id i s
  | none => s.setStatus (.Exception "invalid instruction")

private theorem tbl0 (s : State) (mask : s.readVReg128 0 = 0x1e1a16120e0a0602ffffffffffffffff#128) :
    step s 0x4e0020d2 = (s.writeVReg128 18
      (tbl2 (s.readVReg128 6) (s.readVReg128 7) 0x1e1a16120e0a0602ffffffffffffffff#128)).advancePC := by
  change execInstWithSvc id (.simdTbl true 0 1 false 6 18) s = _
  simp only [execInstWithSvc, mask]
  congr 2
  simp (config := { ground := true }) [tbl2, getSimdLane]

private theorem tbl1 (s : State) (mask : s.readVReg128 1 = 0xffffffffffffffff1e1a16120e0a0602#128) :
    step s 0x4e012213 = (s.writeVReg128 19
      (tbl2 (s.readVReg128 16) (s.readVReg128 17) 0xffffffffffffffff1e1a16120e0a0602#128)).advancePC := by
  change execInstWithSvc id (.simdTbl true 1 1 false 16 19) s = _
  simp only [execInstWithSvc, mask]
  congr 2
  simp (config := { ground := true }) [tbl2, getSimdLane]

private theorem tbl2proof (s : State) (mask : s.readVReg128 2 = 0x1d1915110d090501ffffffffffffffff#128) :
    step s 0x4e0220d2 = (s.writeVReg128 18
      (tbl2 (s.readVReg128 6) (s.readVReg128 7) 0x1d1915110d090501ffffffffffffffff#128)).advancePC := by
  change execInstWithSvc id (.simdTbl true 2 1 false 6 18) s = _
  simp only [execInstWithSvc, mask]
  congr 2
  simp (config := { ground := true }) [tbl2, getSimdLane]

private theorem tbl3 (s : State) (mask : s.readVReg128 3 = 0xffffffffffffffff1d1915110d090501#128) :
    step s 0x4e032214 = (s.writeVReg128 20
      (tbl2 (s.readVReg128 16) (s.readVReg128 17) 0xffffffffffffffff1d1915110d090501#128)).advancePC := by
  change execInstWithSvc id (.simdTbl true 3 1 false 16 20) s = _
  simp only [execInstWithSvc, mask]
  congr 2
  simp (config := { ground := true }) [tbl2, getSimdLane]

private theorem tbl4 (s : State) (mask : s.readVReg128 4 = 0x1c1814100c080400ffffffffffffffff#128) :
    step s 0x4e0420c6 = (s.writeVReg128 6
      (tbl2 (s.readVReg128 6) (s.readVReg128 7) 0x1c1814100c080400ffffffffffffffff#128)).advancePC := by
  change execInstWithSvc id (.simdTbl true 4 1 false 6 6) s = _
  simp only [execInstWithSvc, mask]
  congr 2
  simp (config := { ground := true }) [tbl2, getSimdLane]

private theorem tbl5 (s : State) (mask : s.readVReg128 5 = 0xffffffffffffffff1c1814100c080400#128) :
    step s 0x4e052215 = (s.writeVReg128 21
      (tbl2 (s.readVReg128 16) (s.readVReg128 17) 0xffffffffffffffff1c1814100c080400#128)).advancePC := by
  change execInstWithSvc id (.simdTbl true 5 1 false 16 21) s = _
  simp only [execInstWithSvc, mask]
  congr 2
  simp (config := { ground := true }) [tbl2, getSimdLane]

private theorem merge_as_mask (lo hi : BitVec 128) :
    (lo &&& ~~~(0xffffffffffffffff#128 <<< 64)) |||
      (getSimdLane hi 64 1 <<< 64) = mergeHalves lo hi := by
  unfold mergeHalves getSimdLane
  bv_decide

private theorem join19 (s : State) :
    step s 0x6e184653 = (s.writeVReg128 19
      (mergeHalves (s.readVReg128 19) (s.readVReg128 18))).advancePC := by
  change (s.writeVReg128 19 ((s.readVReg128 19 &&& ~~~(0xffffffffffffffff#128 <<< 64)) |||
    (getSimdLane (s.readVReg128 18) 64 1 <<< 64))).advancePC = _
  rw [merge_as_mask]

private theorem join20 (s : State) :
    step s 0x6e184654 = (s.writeVReg128 20
      (mergeHalves (s.readVReg128 20) (s.readVReg128 18))).advancePC := by
  change (s.writeVReg128 20 ((s.readVReg128 20 &&& ~~~(0xffffffffffffffff#128 <<< 64)) |||
    (getSimdLane (s.readVReg128 18) 64 1 <<< 64))).advancePC = _
  rw [merge_as_mask]

private theorem join21 (s : State) :
    step s 0x6e1844d5 = (s.writeVReg128 21
      (mergeHalves (s.readVReg128 21) (s.readVReg128 6))).advancePC := by
  change (s.writeVReg128 21 ((s.readVReg128 21 &&& ~~~(0xffffffffffffffff#128 <<< 64)) |||
    (getSimdLane (s.readVReg128 6) 64 1 <<< 64))).advancePC = _
  rw [merge_as_mask]

private def masks (s : State) : Prop :=
    s.readVReg128 0#5 = 0x1e1a16120e0a0602ffffffffffffffff#128 ∧
    s.readVReg128 1#5 = 0xffffffffffffffff1e1a16120e0a0602#128 ∧
    s.readVReg128 2#5 = 0x1d1915110d090501ffffffffffffffff#128 ∧
    s.readVReg128 3#5 = 0xffffffffffffffff1d1915110d090501#128 ∧
    s.readVReg128 4#5 = 0x1c1814100c080400ffffffffffffffff#128 ∧
    s.readVReg128 5#5 = 0xffffffffffffffff1c1814100c080400#128
private def shuffleOriginal (s : State) : State :=
  [0x4e0020d2, 0x4e012213, 0x6e184653, 0x4e0220d2, 0x4e0420c6,
    0x4e032214, 0x6e184654, 0x4e052215, 0x6e1844d5].foldl step s

private def nonVector (s : State) : State := { s with vregs := VRegFile.empty }

private theorem shuffleDef (s : State) (h : masks s) :
    let r := shiftedChannel (s.readVReg128 16) (s.readVReg128 17)
      (s.readVReg128 6) (s.readVReg128 7) (s.readVReg128 1#5) (s.readVReg128 0#5)
    let g := shiftedChannel (s.readVReg128 16) (s.readVReg128 17)
      (s.readVReg128 6) (s.readVReg128 7) (s.readVReg128 3#5) (s.readVReg128 2#5)
    let b := shiftedChannel (s.readVReg128 16) (s.readVReg128 17)
      (s.readVReg128 6) (s.readVReg128 7) (s.readVReg128 5#5) (s.readVReg128 4#5)
    (shuffleOriginal s).readVReg128 19 = r ∧
      (shuffleOriginal s).readVReg128 20 = g ∧
      (shuffleOriginal s).readVReg128 21 = b ∧ masks (shuffleOriginal s) ∧
      nonVector (shuffleOriginal s) = nonVector (s.setPC (s.pc + 36)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have readadvance (s : State) (i : BitVec 5) :
      s.advancePC.readVReg128 i = s.readVReg128 i := rfl
  have readwrite (s : State) (i j : BitVec 5) (v : BitVec 128) :
      (s.writeVReg128 i v).readVReg128 j = if j = i then v else s.readVReg128 j := rfl
  simp only [shuffleOriginal, List.foldl_cons, List.foldl_nil]
  rw [tbl0 _ h0]
  rw [tbl1 _ (by simpa [readadvance, readwrite] using h1), join19]
  rw [tbl2proof _ (by simpa [readadvance, readwrite] using h2)]
  rw [tbl4 _ (by simpa [readadvance, readwrite] using h4)]
  rw [tbl3 _ (by simpa [readadvance, readwrite] using h3), join20]
  rw [tbl5 _ (by simpa [readadvance, readwrite] using h5), join21]
  simp [readadvance, readwrite, shiftedChannel, masks, h0, h1, h2, h3, h4, h5,
    nonVector, State.writeVReg128, State.readVReg128, VRegFile.read, VRegFile.write,
    State.advancePC, State.setPC, BitVec.add_assoc]
  simp only [State.readVReg128, VRegFile.read] at h0 h1 h2 h3 h4 h5
  simp [h0, h1, h2, h3, h4, h5]


private def inputBase (s : State) := s.readReg64 (.gpr 14)
private def outputBase (s : State) := s.readReg64 (.gpr 12)

private def vectorL (s : State) : State :=
  [0xad411dc6, 0xf10041ef, 0xacc245d0].foldl step s

private def vectorR (s : State) : State :=
  [0x4cdf01d0, 0xf10041ef].foldl step s

private theorem pairHi (s : State) :
    step s 0xad411dc6 = execInstWithSvc id
      (.ldpSimd .Q128 6 7 (.Offset (.gpr 14) 32)) s := by rfl

private theorem pairLo (s : State) :
    step s 0xacc245d0 = execInstWithSvc id
      (.ldpSimd .Q128 16 17 (.PostIndex (.gpr 14) 64)) s := by rfl

private theorem countWord (s : State) :
    step s 0xf10041ef =
      execInstWithSvc id (.addSubImm .W64 .SUBS (.gpr 15) (.gpr 15) 16 false) s := by rfl

private theorem countVectors (s : State) : (step s 0xf10041ef#32).vregs = s.vregs := by
  rw [show step s 0xf10041ef#32 = _ from countWord s]
  simp [execInstWithSvc, evalAddSub, State.writeReg, State.writeReg64, State.setPState,
    State.advancePC]

private theorem loadWord (s : State) :
    step s 0x4cdf01d0 = execInstWithSvc id (.simdLdStMulti true true 0 4 (.gpr 14) true 31 16) s := by rfl

private def advanceInput (s : State) : State :=
  (step s 0xf10041ef).writeReg64 (.gpr 14) (inputBase s + 64)

private def chunk (s : State) (offset : BitVec 64) : BitVec 128 :=
  s.mem.read128 (inputBase s + offset)

private theorem vectorL_def (s : State)
    (r0 : s.mem.canRead (inputBase s) 16 = true)
    (r1 : s.mem.canRead (inputBase s + 16) 16 = true)
    (r2 : s.mem.canRead (inputBase s + 32) 16 = true)
    (r3 : s.mem.canRead (inputBase s + 48) 16 = true) :
    let hi := ((advanceInput s).writeVReg128 6 (chunk s 32)).writeVReg128 7 (chunk s 48)
    vectorL s = ((hi.writeVReg128 16 (chunk s 0)).writeVReg128 17 (chunk s 16)).advancePC.advancePC := by
  simp [inputBase, State.readReg64, RegFile.read] at r0 r1 r2 r3
  simp only [vectorL, advanceInput, List.foldl_cons, List.foldl_nil, pairHi, pairLo, countWord]
  simp (config := { ground := true }) [execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, SimdMemSize.bytes, Memory.readSimdSized, chunk, inputBase, State.readReg64,
    State.readReg, RegFile.read, RegFile.write, State.writeReg64, State.writeReg, State.setPState,
    State.advancePC, State.writeVReg128, VRegFile.write, evalAddSub, r0, r1, r2, r3, BitVec.add_assoc]

private def channel (s : State) (index : Nat) : BitVec 128 :=
  simdDeinterleaveReg true 0 4 index (chunk s 0) (chunk s 16) (chunk s 32) (chunk s 48)

private theorem vectorR_def (s : State)
    (rd : s.mem.canRead (inputBase s) 64 = true) :
    let lo := ((advanceInput s).writeVReg128 16 (channel s 0)).writeVReg128 17 (channel s 1)
    vectorR s = ((lo.writeVReg128 18 (channel s 2)).writeVReg128 19 (channel s 3)).advancePC := by
  simp [inputBase, State.readReg64, RegFile.read] at rd
  simp only [vectorR, advanceInput, List.foldl_cons, List.foldl_nil, loadWord, countWord]
  simp (config := { ground := true }) [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ,
    SimdMemSize.bytes, Memory.readSimdSized, channel, chunk, inputBase, State.readReg64,
    State.readReg, RegFile.read, RegFile.write, State.writeReg64, State.writeReg, State.setPState,
    State.advancePC, State.writeVReg128, VRegFile.write, evalAddSub, rd, BitVec.add_assoc]
  funext i
  by_cases h : i = 14#5 <;> simp [h]


private def rgbMemory (m : Memory) (addr : BitVec 64) (r g b : BitVec 128) : Memory :=
  simdStoreRegs .Q128
    (simdInterleaveChunk true 0 3 0 (fun reg => if reg = 0 then r else if reg = 1 then g else b))
    3 0 addr m

private def rgbFirst (right : Bool) : BitVec 5 := if right then 18 else 19

private def storeRgbWord (right : Bool) : BitVec 32 := if right then 0x4c9f4192 else 0x4c9f4193

private theorem storeWord (s : State) (right : Bool) :
    step s (storeRgbWord right) =
      execInstWithSvc id (.simdLdStMulti false true 0 3 (.gpr 12) true 31 (rgbFirst right)) s := by
  cases right <;> rfl

private theorem storeRgbDef (s : State) (right : Bool)
    (wr : s.mem.canWrite (outputBase s) 48 = true) :
    let first := rgbFirst right
    let result := rgbMemory s.mem (outputBase s) (s.readVReg128 first)
      (s.readVReg128 (first + 1)) (s.readVReg128 (first + 2))
    step s (storeRgbWord right) =
      ((s.setMem result).writeReg64 (.gpr 12) (outputBase s + 48)).advancePC := by
  rw [storeWord]
  simp [outputBase, State.readReg64, RegFile.read] at wr
  cases right <;>
    simp (config := { ground := true }) [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ,
      SimdMemSize.bytes, rgbFirst, rgbMemory, outputBase, State.readReg64, RegFile.read,
      wr, simdStoreRegs, simdInterleaveChunk]

private def correctStore (s : State) : State :=
  ((advanceInput s).setMem (rgbMemory s.mem (outputBase s) (channel s 2) (channel s 1) (channel s 0))).writeReg64 (.gpr 12) (outputBase s + 48)


private def canReadPairs (s : State) : Prop :=
  s.mem.canRead (inputBase s) 16 = true ∧
  s.mem.canRead (inputBase s + 16) 16 = true ∧
  s.mem.canRead (inputBase s + 32) 16 = true ∧
  s.mem.canRead (inputBase s + 48) 16 = true

private def beforeStoreL (s : State) := shuffleOriginal (vectorL s)

set_option maxHeartbeats 2000000 in
private theorem beforeStoreL_def (s : State) (mh : masks s) (rd : canReadPairs s) :
    let t := beforeStoreL s
    t.readVReg128 19 = channel s 2 ∧ t.readVReg128 20 = channel s 1 ∧
    t.readVReg128 21 = channel s 0 ∧ masks t ∧
    nonVector t = nonVector ((advanceInput s).setPC (s.pc + 48)) := by
  obtain ⟨r0, r1, r2, r3⟩ := rd
  change (shuffleOriginal (vectorL s)).readVReg128 19 = _ ∧
    (shuffleOriginal (vectorL s)).readVReg128 20 = _ ∧
    (shuffleOriginal (vectorL s)).readVReg128 21 = _ ∧
    masks (shuffleOriginal (vectorL s)) ∧ nonVector (shuffleOriginal (vectorL s)) = _
  have prep := vectorL_def s r0 r1 r2 r3
  generalize eqv : vectorL s = prepared at prep ⊢
  have vm : masks prepared := by
    rw [prep]
    simp (config := { ground := true }) [masks, State.readVReg128, State.writeVReg128,
      State.advancePC, State.setPC, VRegFile.read, VRegFile.write, advanceInput, State.writeReg64] at mh ⊢
    rw [show (step s 0xf10041ef#32).vregs = s.vregs from countVectors s]
    exact mh
  obtain ⟨red, green, blue, fixedMasks, frame⟩ := shuffleDef prepared vm
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := vm
  have reads : prepared.readVReg128 16 = chunk s 0 ∧
      prepared.readVReg128 17 = chunk s 16 ∧
      prepared.readVReg128 6 = chunk s 32 ∧
      prepared.readVReg128 7 = chunk s 48 := by
    rw [prep]
    simp [State.readVReg128, State.writeVReg128, State.advancePC, State.setPC,
      VRegFile.read, VRegFile.write]
  obtain ⟨a,b,c,d⟩ := reads
  have headPc : (advanceInput s).pc = s.pc + 4 := by
    simp only [advanceInput, State.writeReg64, countWord, execInstWithSvc, execAddSubImm]
    simp [State.advancePC, State.setPC, State.setPState, State.writeReg, State.writeReg64, evalAddSub]
  refine ⟨?_,?_,?_,fixedMasks,?_⟩
  · change (shuffleOriginal prepared).readVReg128 19 = channel s 2
    rw [red, a, b, c, d, h0, h1]
    exact shiftedBlue ..
  · change (shuffleOriginal prepared).readVReg128 20 = channel s 1
    rw [green, a, b, c, d, h2, h3]
    exact shiftedGreen ..
  · change (shuffleOriginal prepared).readVReg128 21 = channel s 0
    rw [blue, a, b, c, d, h4, h5]
    exact shiftedRed ..
  · rw [frame, prep]
    simp [nonVector, State.writeVReg128, State.advancePC, State.setPC, BitVec.add_assoc, headPc]

private theorem moveGreen (s : State) :
    step s 0x4eb11e33 = (s.writeVReg128 19 (s.readVReg128 17 ||| s.readVReg128 17)).advancePC := rfl

private theorem moveRed (s : State) :
    step s 0x4eb01e14 = (s.writeVReg128 20 (s.readVReg128 16 ||| s.readVReg128 16)).advancePC := rfl

private def beforeStoreR (s : State) := step (step (vectorR s) 0x4eb11e33) 0x4eb01e14

private theorem beforeStoreR_def (s : State) (rd : s.mem.canRead (inputBase s) 64 = true) :
    let t := beforeStoreR s
    t.readVReg128 18 = channel s 2 ∧ t.readVReg128 19 = channel s 1 ∧
    t.readVReg128 20 = channel s 0 ∧
    nonVector t = nonVector ((advanceInput s).setPC (s.pc + 16)) := by
  have headPc : (advanceInput s).pc = s.pc + 4 := by
    simp only [advanceInput, State.writeReg64, countWord, execInstWithSvc, execAddSubImm]
    simp [State.advancePC, State.setPC, State.setPState, State.writeReg, State.writeReg64, evalAddSub]
  let afterCount := advanceInput s
  have countPc : afterCount.pc = s.pc + 4 := headPc
  have body : vectorR s =
      ((((afterCount.writeVReg128 16 (channel s 0)).writeVReg128 17 (channel s 1)).writeVReg128 18 (channel s 2)).writeVReg128 19 (channel s 3)).advancePC :=
    vectorR_def s rd
  simp only [beforeStoreR, body, moveGreen, moveRed, BitVec.or_self]
  change (_ = _ ∧ _ = _ ∧ _ = _ ∧
    ((nonVector afterCount).setPC (afterCount.pc + 4 + 4 + 4)) =
      nonVector (afterCount.setPC (s.pc + 16)))
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [countPc]
  change (nonVector afterCount).setPC (s.pc + 4 + 4 + 4 + 4) =
    (nonVector afterCount).setPC (s.pc + 16)
  simp only [BitVec.add_assoc]
  rfl


private theorem advanceMem (s : State) : (advanceInput s).mem = s.mem := by
  simp only [advanceInput, countWord]
  simp [execInstWithSvc, evalAddSub, State.writeReg, State.writeReg64, State.setPState, State.advancePC]

private theorem advanceOut (s : State) : outputBase (advanceInput s) = outputBase s := by
  simp only [advanceInput, countWord]
  simp (config := { ground := true }) [outputBase, execInstWithSvc, evalAddSub,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setPState,
    State.advancePC, RegFile.read, RegFile.write]

set_option maxHeartbeats 1500000 in
private theorem finishStore {s t : State} {offset : BitVec 64} (right : Bool)
    (frame : nonVector t = nonVector ((advanceInput s).setPC (s.pc + offset)))
    (red : t.readVReg128 (rgbFirst right) = channel s 2)
    (green : t.readVReg128 (rgbFirst right + 1) = channel s 1)
    (blue : t.readVReg128 (rgbFirst right + 2) = channel s 0)
    (wr : s.mem.canWrite (outputBase s) 48 = true) :
    nonVector (step t (storeRgbWord right)) =
      nonVector ((correctStore s).setPC (s.pc + offset + 4)) := by
  have hm := congrArg State.mem frame
  have ho := congrArg outputBase frame
  change t.mem = (advanceInput s).mem at hm
  change outputBase t = outputBase (advanceInput s) at ho
  rw [advanceMem] at hm
  rw [advanceOut] at ho
  have writable : t.mem.canWrite (outputBase t) 48 = true := by simpa [hm, ho] using wr
  rw [storeRgbDef t right writable]
  simp only [red, green, blue, hm, ho]
  have eraseComm (u : State) (m : Memory) (a : BitVec 64) :
      nonVector (((u.setMem m).writeReg64 (.gpr 12) a).advancePC) =
      (((nonVector u).setMem m).writeReg64 (.gpr 12) a).advancePC := by rfl
  rw [eraseComm, frame]
  rfl


private def storedL (s : State) := step (beforeStoreL s) (storeRgbWord false)
private def storedR (s : State) := step (beforeStoreR s) (storeRgbWord true)

private def iterationL (s : State) := step (storedL s) 0x54fffe61
private def iterationR (s : State) :=
  let t := storedR s
  let b := step t 0x54ffff61
  if t.pstate.z then step b 0x14000008 else b

private theorem branchL (s : State) :
    step s 0x54fffe61 = execInstWithSvc id (.bCond .NE (-52)) s := by rfl
private theorem branchR (s : State) :
    step s 0x54ffff61 = execInstWithSvc id (.bCond .NE (-20)) s := by rfl
private theorem exitR (s : State) :
    step s 0x14000008 = execInstWithSvc id (.b 32) s := by rfl

private theorem branchL_state (s : State) :
    step s 0x54fffe61 = s.setPC (if s.pstate.z then s.pc + 4 else s.pc - 52) := by
  rw [branchL]
  cases h : s.pstate.z <;> simp [execInstWithSvc, ConditionHolds, h, State.advancePC,
    State.setPC, BitVec.sub_eq_add_neg] <;> rfl

private theorem branchR_state (s : State) :
    (if s.pstate.z then step (step s 0x54ffff61) 0x14000008 else step s 0x54ffff61) =
      s.setPC (if s.pstate.z then s.pc + 36 else s.pc - 20) := by
  cases h : s.pstate.z
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [branchR]
    simp [execInstWithSvc, ConditionHolds, h, State.setPC, BitVec.sub_eq_add_neg]
  · simp only [h, ↓reduceIte]
    rw [exitR, branchR]
    simp [execInstWithSvc, ConditionHolds, h, State.advancePC, State.setPC, BitVec.add_assoc]

private theorem correctStore_vectors (s : State) (vectors : VRegFile) :
    nonVector (correctStore { s with vregs := vectors }) = nonVector (correctStore s) := by
  simp only [nonVector, correctStore, advanceInput, countWord, execInstWithSvc, execAddSubImm]
  simp [inputBase, outputBase, channel, chunk, State.readReg64, State.readReg, State.writeReg,
    State.writeReg64, State.setPState, State.advancePC, State.setPC, State.setMem, evalAddSub]

set_option maxHeartbeats 2000000 in
private theorem iterationObs (s : State) (rightVectors : VRegFile) (mh : masks s)
    (rl : canReadPairs s) (rr : s.mem.canRead (inputBase s) 64 = true)
    (wr : s.mem.canWrite (outputBase s) 48 = true) :
    nonVector (iterationL s) = nonVector (iterationR { s with vregs := rightVectors }) ∧
      masks (iterationL s) ∧
      ((iterationL s).pc = s.pc ∨ (iterationL s).pc = s.pc + 56) := by
  obtain ⟨lr, lg, lb, lm, lf⟩ := beforeStoreL_def s mh rl
  let sr := { s with vregs := rightVectors }
  obtain ⟨rr0, rr1, rr2, rf⟩ := beforeStoreR_def sr rr
  have left := finishStore false lf lr lg lb wr
  have right := finishStore true rf rr0 rr1 rr2 (show sr.mem.canWrite (outputBase sr) 48 = true from wr)
  change nonVector (storedL s) = nonVector ((correctStore s).setPC (s.pc + 48 + 4)) at left
  change nonVector (storedR sr) = nonVector ((correctStore sr).setPC (sr.pc + 16 + 4)) at right
  have preserve : masks (storedL s) := by
    unfold storedL
    have hw : (beforeStoreL s).mem.canWrite (outputBase (beforeStoreL s)) 48 = true := by
      have hm := congrArg State.mem lf
      have ho := congrArg outputBase lf
      change (beforeStoreL s).mem = (advanceInput s).mem at hm
      change outputBase (beforeStoreL s) = outputBase (advanceInput s) at ho
      rw [advanceMem] at hm
      rw [advanceOut] at ho
      rw [hm, ho]
      exact wr
    rw [storeRgbDef _ _ hw]
    exact lm
  unfold iterationL iterationR
  rw [branchL_state, branchR_state]
  refine ⟨?_, preserve, ?_⟩
  · have lp := congrArg State.pc left
    change (storedL s).pc = s.pc + 48 + 4 at lp
    have lz := congrArg (fun t : State => t.pstate.z) left
    change (storedL s).pstate.z = (correctStore s).pstate.z at lz
    have rp := congrArg State.pc right
    change (storedR sr).pc = s.pc + 16 + 4 at rp
    have rz := congrArg (fun t : State => t.pstate.z) right
    change (storedR sr).pstate.z = (correctStore sr).pstate.z at rz
    have common := correctStore_vectors s rightVectors
    have maskz := congrArg (fun t : State => t.pstate.z) common
    change (correctStore sr).pstate.z = (correctStore s).pstate.z at maskz
    change (nonVector (storedL s)).setPC
      (if (storedL s).pstate.z then (storedL s).pc + 4 else (storedL s).pc - 52) =
      (nonVector (storedR sr)).setPC
      (if (storedR sr).pstate.z then (storedR sr).pc + 36 else (storedR sr).pc - 20)
    rw [left, right, lp, rp, lz, rz, maskz]
    change (nonVector (correctStore s)).setPC _ = (nonVector (correctStore sr)).setPC _
    rw [← common]
    apply congrArg (nonVector (correctStore s)).setPC
    split <;> bv_omega
  · have lp := congrArg State.pc left
    change (storedL s).pc = s.pc + 48 + 4 at lp
    change ((if (storedL s).pstate.z then (storedL s).pc + 4 else (storedL s).pc - 52) = s.pc) ∨ _
    simp only [State.setPC]
    rw [lp]
    split
    · right; bv_omega
    · left; bv_omega

open NoCompiler

private def entry : Word := 0xa4e98
private def loopHead : Word := 0xa4ea0
private def loopExit : Word := 0xa4ed8
private def block : Dom := [(entry, 64)]

private def wordsL : Array (BitVec 32) :=
  #[0x9100044e, 0xaa0b03ef, 0xad411dc6, 0xf10041ef, 0xacc245d0, 0x4e0020d2, 0x4e012213,
    0x6e184653, 0x4e0220d2, 0x4e0420c6, 0x4e032214, 0x6e184654, 0x4e052215, 0x6e1844d5,
    0x4c9f4193, 0x54fffe61]
private def wordsR : Array (BitVec 32) :=
  #[0x9100044e, 0xaa0b03ef, 0x4cdf01d0, 0xf10041ef, 0x4eb11e33, 0x4eb01e14, 0x4c9f4192, 0x54ffff61, 0x14000008,
    0, 0, 0, 0, 0, 0, 0]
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


private theorem pairHiLaw (s : State) (live : (step s 0xad411dc6).status = .Running) :
    s.mem.canRead (inputBase s + 32) 16 = true ∧
    s.mem.canRead (inputBase s + 48) 16 = true ∧
    (step s 0xad411dc6).pc = s.pc + 4 ∧
    (step s 0xad411dc6).mem = s.mem ∧
    inputBase (step s 0xad411dc6) = inputBase s := by
  simp only [pairHi, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    SimdMemSize.bytes, inputBase, Prod.fst, Prod.snd, BitVec.add_assoc] at live ⊢
  cases r0 : s.mem.canRead (inputBase s + 32) 16 <;> cases r1 : s.mem.canRead (inputBase s + 48) 16 <;>
    simp_all [inputBase, outputBase, State.setStatus, State.advancePC, State.setPC, State.writeVReg128, State.readReg64, State.writeReg64, State.setMem, BitVec.add_assoc]

private theorem pairLoLaw (s : State) (live : (step s 0xacc245d0).status = .Running) :
    s.mem.canRead (inputBase s) 16 = true ∧
    s.mem.canRead (inputBase s + 16) 16 = true ∧
    (step s 0xacc245d0).pc = s.pc + 4 := by
  simp only [pairLo, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    SimdMemSize.bytes, inputBase, Prod.fst, Prod.snd] at live ⊢
  cases r0 : s.mem.canRead (inputBase s) 16 <;> cases r1 : s.mem.canRead (inputBase s + 16) 16 <;>
    simp_all [inputBase, outputBase, State.setStatus, State.advancePC, State.setPC, State.writeVReg128, State.readReg64, State.writeReg64, State.setMem, BitVec.add_assoc]

private theorem loadLaw (s : State) (live : (step s 0x4cdf01d0).status = .Running) :
    s.mem.canRead (inputBase s) 64 = true ∧ (step s 0x4cdf01d0).pc = s.pc + 4 := by
  rw [loadWord] at live ⊢
  simp only [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, SimdMemSize.bytes,
    Nat.reduceMul, inputBase, ↓reduceIte] at live ⊢
  cases r0 : s.mem.canRead (inputBase s) 64 <;>
    simp_all [inputBase, outputBase, State.setStatus, State.advancePC, State.setPC, State.writeVReg128, State.readReg64, State.writeReg64, State.setMem, BitVec.add_assoc]

private theorem storeLaw (s : State) (right : Bool)
    (live : (step s (storeRgbWord right)).status = .Running) :
    s.mem.canWrite (outputBase s) 48 = true ∧ (step s (storeRgbWord right)).pc = s.pc + 4 := by
  rw [storeWord] at live ⊢
  simp only [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, SimdMemSize.bytes,
    Nat.reduceMul, outputBase, ↓reduceIte] at live ⊢
  cases r0 : s.mem.canWrite (outputBase s) 48 <;>
    simp_all [inputBase, outputBase, State.setStatus, State.advancePC, State.setPC, State.writeVReg128, State.readReg64, State.writeReg64, State.setMem, BitVec.add_assoc]

private theorem countLaw (s : State) :
    (step s 0xf10041ef).pc = s.pc + 4 ∧
      (step s 0xf10041ef).mem = s.mem ∧ inputBase (step s 0xf10041ef) = inputBase s := by
  rw [countWord]
  simp (config := { ground := true }) [execInstWithSvc, evalAddSub, State.advancePC,
    State.setPState, State.readReg, State.readReg64, State.writeReg64, State.writeReg,
    RegFile.read, RegFile.write, inputBase]


private theorem pc_4e0020d2 (s : State) : (step s 0x4e0020d2).pc = s.pc + 4 := by rfl

private theorem pc_4e012213 (s : State) : (step s 0x4e012213).pc = s.pc + 4 := by rfl

private theorem pc_6e184653 (s : State) : (step s 0x6e184653).pc = s.pc + 4 := by rfl

private theorem pc_4e0220d2 (s : State) : (step s 0x4e0220d2).pc = s.pc + 4 := by rfl

private theorem pc_4e0420c6 (s : State) : (step s 0x4e0420c6).pc = s.pc + 4 := by rfl

private theorem pc_4e032214 (s : State) : (step s 0x4e032214).pc = s.pc + 4 := by rfl

private theorem pc_6e184654 (s : State) : (step s 0x6e184654).pc = s.pc + 4 := by rfl

private theorem pc_4e052215 (s : State) : (step s 0x4e052215).pc = s.pc + 4 := by rfl

private theorem pc_6e1844d5 (s : State) : (step s 0x6e1844d5).pc = s.pc + 4 := by rfl

set_option maxHeartbeats 900000 in
private theorem peelL {n : Nat} {s t : State} (pc : s.pc = loopHead)
    (live : s.status = .Running) (mh : masks s) (run : PathN codeL n s t) :
    ∃ k < n, PathN codeL k (iterationL s) t ∧ (iterationL s).status = .Running ∧
      canReadPairs s ∧ s.mem.canWrite (outputBase s) 48 = true := by
  let s1 := step s 0xad411dc6
  obtain ⟨n1, len1, live1, run1⟩ :=
    peel (c := codeL) (a := 0xa4ea0) (w := 0xad411dc6) (i := .ldpSimd .Q128 6 7 (.Offset (.gpr 14) 32))
      pc (by decide) live (by decide) (by decide) (by intro u; rfl) (by decide) run
  change PathN codeL n1 s1 t at run1
  change s1.status = .Running at live1
  obtain ⟨r2, r3, p1, m1, a1⟩ := pairHiLaw s live1
  have pc1 : s1.pc = 0xa4ea4 := by
    change (step s 0xad411dc6).pc = _
    rw [p1, pc] <;> rfl
  let s2 := step s1 0xf10041ef
  obtain ⟨n2, len2, live2, run2⟩ :=
    peel (c := codeL) (a := 0xa4ea4) (w := 0xf10041ef) (i := .addSubImm .W64 .SUBS (.gpr 15) (.gpr 15) 16 false)
      pc1 (by decide) live1 (by decide) (by decide) (by intro u; rfl) (by decide) run1
  change PathN codeL n2 s2 t at run2
  change s2.status = .Running at live2
  obtain ⟨p2, m2, a2⟩ := countLaw s1
  have pc2 : s2.pc = 0xa4ea8 := by
    change (step s1 0xf10041ef).pc = _
    rw [p2, pc1] <;> rfl
  let s3 := step s2 0xacc245d0
  obtain ⟨n3, len3, live3, run3⟩ :=
    peel (c := codeL) (a := 0xa4ea8) (w := 0xacc245d0) (i := .ldpSimd .Q128 16 17 (.PostIndex (.gpr 14) 64))
      pc2 (by decide) live2 (by decide) (by decide) (by intro u; rfl) (by decide) run2
  change PathN codeL n3 s3 t at run3
  change s3.status = .Running at live3
  obtain ⟨r0', r1', p3⟩ := pairLoLaw s2 live3
  have r0 : s.mem.canRead (inputBase s) 16 = true := by rwa [m2, m1, a2, a1] at r0'
  have r1 : s.mem.canRead (inputBase s + 16) 16 = true := by rwa [m2, m1, a2, a1] at r1'
  have pc3 : s3.pc = 0xa4eac := by
    change (step s2 0xacc245d0).pc = _
    rw [p3, pc2] <;> rfl
  let s4 := step s3 0x4e0020d2
  obtain ⟨n4, len4, live4, run4⟩ :=
    peel (c := codeL) (a := 0xa4eac) (w := 0x4e0020d2) (i := .simdTbl true 0 1 false 6 18)
      pc3 (by decide) live3 (by decide) (by decide) (by intro u; rfl) (by decide) run3
  change PathN codeL n4 s4 t at run4
  change s4.status = .Running at live4
  have pc4 : s4.pc = 0xa4eb0 := by
    change (step s3 0x4e0020d2).pc = _
    rw [pc_4e0020d2 s3, pc3] <;> rfl
  let s5 := step s4 0x4e012213
  obtain ⟨n5, len5, live5, run5⟩ :=
    peel (c := codeL) (a := 0xa4eb0) (w := 0x4e012213) (i := .simdTbl true 1 1 false 16 19)
      pc4 (by decide) live4 (by decide) (by decide) (by intro u; rfl) (by decide) run4
  change PathN codeL n5 s5 t at run5
  change s5.status = .Running at live5
  have pc5 : s5.pc = 0xa4eb4 := by
    change (step s4 0x4e012213).pc = _
    rw [pc_4e012213 s4, pc4] <;> rfl
  let s6 := step s5 0x6e184653
  obtain ⟨n6, len6, live6, run6⟩ :=
    peel (c := codeL) (a := 0xa4eb4) (w := 0x6e184653) (i := .simdInsDup true true 24 8 18 19)
      pc5 (by decide) live5 (by decide) (by decide) (by intro u; rfl) (by decide) run5
  change PathN codeL n6 s6 t at run6
  change s6.status = .Running at live6
  have pc6 : s6.pc = 0xa4eb8 := by
    change (step s5 0x6e184653).pc = _
    rw [pc_6e184653 s5, pc5] <;> rfl
  let s7 := step s6 0x4e0220d2
  obtain ⟨n7, len7, live7, run7⟩ :=
    peel (c := codeL) (a := 0xa4eb8) (w := 0x4e0220d2) (i := .simdTbl true 2 1 false 6 18)
      pc6 (by decide) live6 (by decide) (by decide) (by intro u; rfl) (by decide) run6
  change PathN codeL n7 s7 t at run7
  change s7.status = .Running at live7
  have pc7 : s7.pc = 0xa4ebc := by
    change (step s6 0x4e0220d2).pc = _
    rw [pc_4e0220d2 s6, pc6] <;> rfl
  let s8 := step s7 0x4e0420c6
  obtain ⟨n8, len8, live8, run8⟩ :=
    peel (c := codeL) (a := 0xa4ebc) (w := 0x4e0420c6) (i := .simdTbl true 4 1 false 6 6)
      pc7 (by decide) live7 (by decide) (by decide) (by intro u; rfl) (by decide) run7
  change PathN codeL n8 s8 t at run8
  change s8.status = .Running at live8
  have pc8 : s8.pc = 0xa4ec0 := by
    change (step s7 0x4e0420c6).pc = _
    rw [pc_4e0420c6 s7, pc7] <;> rfl
  let s9 := step s8 0x4e032214
  obtain ⟨n9, len9, live9, run9⟩ :=
    peel (c := codeL) (a := 0xa4ec0) (w := 0x4e032214) (i := .simdTbl true 3 1 false 16 20)
      pc8 (by decide) live8 (by decide) (by decide) (by intro u; rfl) (by decide) run8
  change PathN codeL n9 s9 t at run9
  change s9.status = .Running at live9
  have pc9 : s9.pc = 0xa4ec4 := by
    change (step s8 0x4e032214).pc = _
    rw [pc_4e032214 s8, pc8] <;> rfl
  let s10 := step s9 0x6e184654
  obtain ⟨n10, len10, live10, run10⟩ :=
    peel (c := codeL) (a := 0xa4ec4) (w := 0x6e184654) (i := .simdInsDup true true 24 8 18 20)
      pc9 (by decide) live9 (by decide) (by decide) (by intro u; rfl) (by decide) run9
  change PathN codeL n10 s10 t at run10
  change s10.status = .Running at live10
  have pc10 : s10.pc = 0xa4ec8 := by
    change (step s9 0x6e184654).pc = _
    rw [pc_6e184654 s9, pc9] <;> rfl
  let s11 := step s10 0x4e052215
  obtain ⟨n11, len11, live11, run11⟩ :=
    peel (c := codeL) (a := 0xa4ec8) (w := 0x4e052215) (i := .simdTbl true 5 1 false 16 21)
      pc10 (by decide) live10 (by decide) (by decide) (by intro u; rfl) (by decide) run10
  change PathN codeL n11 s11 t at run11
  change s11.status = .Running at live11
  have pc11 : s11.pc = 0xa4ecc := by
    change (step s10 0x4e052215).pc = _
    rw [pc_4e052215 s10, pc10] <;> rfl
  let s12 := step s11 0x6e1844d5
  obtain ⟨n12, len12, live12, run12⟩ :=
    peel (c := codeL) (a := 0xa4ecc) (w := 0x6e1844d5) (i := .simdInsDup true true 24 8 6 21)
      pc11 (by decide) live11 (by decide) (by decide) (by intro u; rfl) (by decide) run11
  change PathN codeL n12 s12 t at run12
  change s12.status = .Running at live12
  have pc12 : s12.pc = 0xa4ed0 := by
    change (step s11 0x6e1844d5).pc = _
    rw [pc_6e1844d5 s11, pc11] <;> rfl
  let s13 := step s12 0x4c9f4193
  obtain ⟨n13, len13, live13, run13⟩ :=
    peel (c := codeL) (a := 0xa4ed0) (w := 0x4c9f4193) (i := .simdLdStMulti false true 0 3 (.gpr 12) true 31 19)
      pc12 (by decide) live12 (by decide) (by decide) (by intro u; rfl) (by decide) run12
  change PathN codeL n13 s13 t at run13
  change s13.status = .Running at live13

  obtain ⟨wr', storePc⟩ := storeLaw s12 false live13
  have frame := (beforeStoreL_def s mh ⟨r0, r1, r2, r3⟩).2.2.2.2
  have wr : s.mem.canWrite (outputBase s) 48 = true := by
    have m := congrArg State.mem frame
    have a := congrArg outputBase frame
    change s12.mem = (advanceInput s).mem at m
    change outputBase s12 = outputBase (advanceInput s) at a
    rw [advanceMem] at m
    rw [advanceOut] at a
    rwa [m, a] at wr'
  have pc13 : s13.pc = 0xa4ed4 := by
    change (step s12 (storeRgbWord false)).pc = _
    rw [storePc, pc12] <;> rfl
  let s14 := step s13 0x54fffe61
  obtain ⟨n14, len14, live14, run14⟩ :=
    peel (c := codeL) (a := 0xa4ed4) (w := 0x54fffe61) (i := .bCond .NE (-52))
      pc13 (by decide) live13 (by decide) (by decide) (by intro u; rfl) (by decide) run13
  change PathN codeL n14 s14 t at run14
  change s14.status = .Running at live14
  exact ⟨n14, by omega, run14, live14, ⟨r0, r1, r2, r3⟩, wr⟩

private theorem peelR {n : Nat} {s t : State} (pc : s.pc = loopHead)
    (live : s.status = .Running) (run : PathN codeR n s t) :
    ∃ k < n, PathN codeR k (iterationR s) t ∧ (iterationR s).status = .Running ∧
      s.mem.canRead (inputBase s) 64 = true ∧ s.mem.canWrite (outputBase s) 48 = true := by
  let s1 := step s 0x4cdf01d0
  obtain ⟨n1, len1, live1, run1⟩ :=
    peel (c := codeR) (a := 0xa4ea0) (w := 0x4cdf01d0) (i := .simdLdStMulti true true 0 4 (.gpr 14) true 31 16)
      pc (by decide) live (by decide) (by decide) (by intro u; rfl) (by decide) run
  change PathN codeR n1 s1 t at run1
  change s1.status = .Running at live1
  obtain ⟨rd, p1⟩ := loadLaw s live1
  have pc1 : s1.pc = 0xa4ea4 := by
    change (step s 0x4cdf01d0).pc = _
    rw [p1, pc] <;> rfl
  let s2 := step s1 0xf10041ef
  obtain ⟨n2, len2, live2, run2⟩ :=
    peel (c := codeR) (a := 0xa4ea4) (w := 0xf10041ef) (i := .addSubImm .W64 .SUBS (.gpr 15) (.gpr 15) 16 false)
      pc1 (by decide) live1 (by decide) (by decide) (by intro u; rfl) (by decide) run1
  change PathN codeR n2 s2 t at run2
  change s2.status = .Running at live2
  obtain ⟨p2, m2, a2⟩ := countLaw s1
  have pc2 : s2.pc = 0xa4ea8 := by
    change (step s1 0xf10041ef).pc = _
    rw [p2, pc1] <;> rfl
  let s3 := step s2 0x4eb11e33
  obtain ⟨n3, len3, live3, run3⟩ :=
    peel (c := codeR) (a := 0xa4ea8) (w := 0x4eb11e33) (i := .simdThreeSame true false 2 17 3 17 19)
      pc2 (by decide) live2 (by decide) (by decide) (by intro u; rfl) (by decide) run2
  change PathN codeR n3 s3 t at run3
  change s3.status = .Running at live3
  have pc3 : s3.pc = 0xa4eac := by
    change (step s2 0x4eb11e33).pc = _
    rw [moveGreen]
    change s2.pc + 4 = _
    rw [pc2] <;> rfl
  let s4 := step s3 0x4eb01e14
  obtain ⟨n4, len4, live4, run4⟩ :=
    peel (c := codeR) (a := 0xa4eac) (w := 0x4eb01e14) (i := .simdThreeSame true false 2 16 3 16 20)
      pc3 (by decide) live3 (by decide) (by decide) (by intro u; rfl) (by decide) run3
  change PathN codeR n4 s4 t at run4
  change s4.status = .Running at live4
  have pc4 : s4.pc = 0xa4eb0 := by
    change (step s3 0x4eb01e14).pc = _
    rw [moveRed]
    change s3.pc + 4 = _
    rw [pc3] <;> rfl
  let s5 := step s4 0x4c9f4192
  obtain ⟨n5, len5, live5, run5⟩ :=
    peel (c := codeR) (a := 0xa4eb0) (w := 0x4c9f4192) (i := .simdLdStMulti false true 0 3 (.gpr 12) true 31 18)
      pc4 (by decide) live4 (by decide) (by decide) (by intro u; rfl) (by decide) run4
  change PathN codeR n5 s5 t at run5
  change s5.status = .Running at live5

  obtain ⟨wr', storePc⟩ := storeLaw s4 true live5
  have frame := (beforeStoreR_def s rd).2.2.2
  have wr : s.mem.canWrite (outputBase s) 48 = true := by
    have m := congrArg State.mem frame
    have a := congrArg outputBase frame
    change s4.mem = (advanceInput s).mem at m
    change outputBase s4 = outputBase (advanceInput s) at a
    rw [advanceMem] at m
    rw [advanceOut] at a
    rwa [m, a] at wr'
  have pc5 : s5.pc = 0xa4eb4 := by
    change (step s4 (storeRgbWord true)).pc = _
    rw [storePc, pc4] <;> rfl
  let s6 := step s5 0x54ffff61
  obtain ⟨n6, len6, live6, run6⟩ :=
    peel (c := codeR) (a := 0xa4eb4) (w := 0x54ffff61) (i := .bCond .NE (-20))
      pc5 (by decide) live5 (by decide) (by decide) (by intro u; rfl) (by decide) run5
  change PathN codeR n6 s6 t at run6
  change s6.status = .Running at live6
  by_cases z : s5.pstate.z = true
  · have branchPc : s6.pc = 0xa4eb8 := by
      change (step s5 0x54ffff61).pc = _
      rw [branchR]
      simp only [execInstWithSvc, ConditionHolds, z, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, State.advancePC, State.setPC]
      rw [pc5] <;> rfl
    obtain ⟨k, len, live', tail⟩ :=
      peel (c := codeR) (a := 0xa4eb8) (w := 0x14000008) (i := .b 32)
        branchPc (by decide) live6 (by decide) (by decide) (by intro u; rfl) (by decide) run6
    have eq : iterationR s = step s6 0x14000008 := by
      unfold iterationR
      change (if s5.pstate.z then step s6 0x14000008 else s6) = _
      simp only [z, ↓reduceIte]
    exact ⟨k, by omega, by rwa [eq], by rwa [eq], rd, wr⟩
  · have eq : iterationR s = s6 := by
      unfold iterationR
      change (if s5.pstate.z then step s6 0x14000008 else s6) = _
      exact if_neg z
    exact ⟨n6, by omega, by rwa [eq], by rwa [eq], rd, wr⟩

private theorem runRelation {n m : Nat} {l r lf rf : State}
    (lp : l.pc = loopHead) (rp : r.pc = loopHead)
    (ll : l.status = .Running) (rl : r.status = .Running)
    (mask : masks l) (same : nonVector l = nonVector r)
    (left : PathN codeL n l lf) (right : PathN codeR m r rf) :
    nonVector lf = nonVector rf := by
  induction n using Nat.strongRecOn generalizing m l r lf rf with
  | ind n ih =>
    obtain ⟨k, hk, ls, ll', lread, lwrite⟩ := peelL lp ll mask left
    obtain ⟨j, _, rs, rl', rread, _⟩ := peelR rp rl right
    have replace : { l with vregs := r.vregs } = r := by
      have h := congrArg (fun s : State => { s with vregs := r.vregs }) same
      dsimp only [nonVector] at h
      cases r
      exact h
    have read : l.mem.canRead (inputBase l) 64 = true := by
      rw [← replace] at rread
      exact rread
    obtain ⟨stepSame, nextMasks, nextPC⟩ := iterationObs l r.vregs mask lread read lwrite
    rw [replace] at stepSame
    have alignPc := congrArg State.pc stepSame
    change (iterationL l).pc = (iterationR r).pc at alignPc
    rcases nextPC with again | exit
    · rw [lp] at again
      exact ih k hk again (alignPc.symm.trans again) ll' rl' nextMasks stepSame ls rs
    · have lExit : (iterationL l).pc = loopExit := by rw [exit, lp] <;> rfl
      have outside : ¬ block.mem loopExit := by decide
      have lfin := ls.final (fun h => outside (lExit ▸ h.1))
      have rfin := rs.final (fun h => outside ((alignPc.symm.trans lExit) ▸ h.1))
      rw [lfin, rfin]
      exact stepSame

private def setup (s : State) : State := step (step s 0x9100044e) 0xaa0b03ef

private theorem peelSetup {c : Code} {n : Nat} {s t : State} (pc : s.pc = entry)
    (live : s.status = .Running)
    (fetch1 : c.fetch entry = some 0x9100044e)
    (fetch2 : c.fetch 0xa4e9c = some 0xaa0b03ef)
    (run : PathN c n s t) :
    ∃ k, PathN c k (setup s) t ∧ (setup s).status = .Running ∧
      (setup s).pc = loopHead ∧ (masks s → masks (setup s)) := by
  have pc1 : (step s 0x9100044e).pc = 0xa4e9c := by
    change s.pc + 4 = _
    rw [pc] <;> rfl
  obtain ⟨k1, _, l1, r1⟩ :=
    peel (i := .addSubImm .W64 .ADD (.gpr 14) (.gpr 2) 1 false)
      pc (by decide) live fetch1 (by decide) (by intro u; rfl) (by decide) run
  obtain ⟨k2, _, l2, r2⟩ :=
    peel (i := .logicalShift .W64 .ORR (.gpr 15) .xzr (.gpr 11) .LSL 0)
      pc1 (by decide) l1 fetch2 (by decide) (by intro u; rfl) (by decide) r1
  refine ⟨k2, r2, l2, ?_, ?_⟩
  · change (step s 0x9100044e).pc + 4 = _
    rw [pc1] <;> rfl
  · exact id

/-- Equivalence at the loop boundary for all pairs of finished machine runs. -/
theorem partialEquiv :
    ISA.AArch64.Rel.PartialEquiv codeL block entry codeR block entry masks
      { outs := List.range 32 |>.filterMap (fun r => if hr : r < 32 then some ⟨r, hr⟩ else none)
        zone := 0 } := by
  intro s sl sr pre left right
  obtain ⟨nl, hl⟩ := Core.Run.toN left
  obtain ⟨nr, hr⟩ := Core.Run.toN right
  have setEntry : s.setPC entry = s := by
    rw [← pre.1]
    cases s
    rfl
  change PathN codeR nr (s.setPC entry) sr at hr
  rw [setEntry] at hr
  obtain ⟨kl, fl, ll, lp, lm⟩ := peelSetup pre.1 pre.2.1.live (by decide) (by decide) hl
  obtain ⟨kr, fr, rl, rp, _⟩ := peelSetup pre.1 pre.2.1.live (by decide) (by decide) hr
  have final := runRelation lp rp ll rl (lm pre.2.2) rfl fl fr
  have pc := congrArg State.pc final
  have status := congrArg State.status final
  refine ⟨pc, status, ?_, ?_⟩
  · intro r _
    have same := congrArg (ISA.AArch64.reg · r) final
    exact same
  · intro a _
    have same := congrArg (ISA.AArch64.mem · a) final
    exact same

end GStreamer.PackBgrSixteen
