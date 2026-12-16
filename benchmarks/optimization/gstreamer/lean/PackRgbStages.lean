import Arm64.Trusted.ISA.Eval
import Arm64.Trusted.ISA.Decode
import Std.Tactic.BVDecide

/-! The vector read, shuffle and store operations for the 16-pixel path
in the released GStreamer `pack_RGB` loop. The LD4 candidate reuses the
original shifted input address and leaves the table registers intact. -/
namespace GStreamer.PackRgbSixteen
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

private theorem tbl0 (s : State) (mask : s.readVReg128 0 = 0x1c1814100c080400ffffffffffffffff#128) :
    step s 0x4e0020d2 = (s.writeVReg128 18
      (tbl2 (s.readVReg128 6) (s.readVReg128 7) 0x1c1814100c080400ffffffffffffffff#128)).advancePC := by
  change execInstWithSvc id (.simdTbl true 0 1 false 6 18) s = _
  simp only [execInstWithSvc, mask]
  congr 2
  simp (config := { ground := true }) [tbl2, getSimdLane]

private theorem tbl1 (s : State) (mask : s.readVReg128 1 = 0xffffffffffffffff1c1814100c080400#128) :
    step s 0x4e012213 = (s.writeVReg128 19
      (tbl2 (s.readVReg128 16) (s.readVReg128 17) 0xffffffffffffffff1c1814100c080400#128)).advancePC := by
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

private theorem tbl4 (s : State) (mask : s.readVReg128 4 = 0x1e1a16120e0a0602ffffffffffffffff#128) :
    step s 0x4e0420c6 = (s.writeVReg128 6
      (tbl2 (s.readVReg128 6) (s.readVReg128 7) 0x1e1a16120e0a0602ffffffffffffffff#128)).advancePC := by
  change execInstWithSvc id (.simdTbl true 4 1 false 6 6) s = _
  simp only [execInstWithSvc, mask]
  congr 2
  simp (config := { ground := true }) [tbl2, getSimdLane]

private theorem tbl5 (s : State) (mask : s.readVReg128 5 = 0xffffffffffffffff1e1a16120e0a0602#128) :
    step s 0x4e052215 = (s.writeVReg128 21
      (tbl2 (s.readVReg128 16) (s.readVReg128 17) 0xffffffffffffffff1e1a16120e0a0602#128)).advancePC := by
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
    s.readVReg128 0#5 = 0x1c1814100c080400ffffffffffffffff#128 ∧
    s.readVReg128 1#5 = 0xffffffffffffffff1c1814100c080400#128 ∧
    s.readVReg128 2#5 = 0x1d1915110d090501ffffffffffffffff#128 ∧
    s.readVReg128 3#5 = 0xffffffffffffffff1d1915110d090501#128 ∧
    s.readVReg128 4#5 = 0x1e1a16120e0a0602ffffffffffffffff#128 ∧
    s.readVReg128 5#5 = 0xffffffffffffffff1e1a16120e0a0602#128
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

private def rgbFirst (right : Bool) : BitVec 5 := if right then 16 else 19

private def storeRgbWord (right : Bool) : BitVec 32 := if right then 0x4c9f4190 else 0x4c9f4193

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
  ((advanceInput s).setMem (rgbMemory s.mem (outputBase s) (channel s 0) (channel s 1) (channel s 2))).writeReg64 (.gpr 12) (outputBase s + 48)



end GStreamer.PackRgbSixteen
