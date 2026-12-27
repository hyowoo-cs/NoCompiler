import Arithmetic
import Arm64.Trusted.ISA.Eval
import Arm64.Trusted.ISA.Decode

open Arm64
namespace Tflm

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

-- The three sites use the first input, second input and output multipliers.
theorem decodeRdm :
    decode 0x2ea1b463 = some (.simdThreeSame false true 2 1 22 3 3) ∧
    decode 0x2ea2b463 = some (.simdThreeSame false true 2 2 22 3 3) ∧
    decode 0x2ea0b463 = some (.simdThreeSame false true 2 0 22 3 3) := by
  exact ⟨rfl, rfl, rfl⟩

abbrev Vec := BitVec 128
def mask : Vec := 0xffffffff

theorem lowZip (a b : Vec) (f : Vec → Vec → Vec) :
    (zipSimdLanes false 32 a b f &&& mask) = (f (a &&& mask) (b &&& mask) &&& mask) := by
  simp [zipSimdLanes, mask, List.range']
  generalize f (a &&& 4294967295#128) (b &&& 4294967295#128) = x
  generalize f ((a >>> 32) &&& 4294967295#128) ((b >>> 32) &&& 4294967295#128) = y
  bv_decide

theorem productBound (a b : Int) (ha : -2147483648 ≤ a ∧ a ≤ 2147483647)
    (hb : -2147483648 ≤ b ∧ b ≤ 2147483647) :
    a*b = 4611686018427387904 ∨
      (-4611686016279904256 ≤ a*b ∧ a*b ≤ 4611686016279904256) := by
  by_cases h : a = -2147483648
  · subst a
    omega
  · by_cases s : b ≥ 0
    · have := Int.mul_le_mul_of_nonneg_right ha.1 s
      have := Int.mul_le_mul_of_nonneg_right ha.2 s
      omega
    · have l := Int.mul_le_mul_of_nonneg_right (show -2147483647 ≤ a by omega) (show 0 ≤ -b by omega)
      have u := Int.mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ -b by omega)
      simp only [Int.mul_neg] at l u
      omega

theorem laneBound (v : Vec) :
    -2147483648 ≤ simdLaneSInt 32 (v &&& mask) ∧
      simdLaneSInt 32 (v &&& mask) ≤ 2147483647 := by
  let x := v &&& mask
  have clear : x &&& ((1#128 <<< 32) - 1#128) = x := by unfold x mask; bv_decide
  have hi : x.getLsbD 31 = true → 2147483648#128 ≤ x ∧ x ≤ 4294967295#128 := by
    unfold x mask
    bv_decide
  have lo : x.getLsbD 31 ≠ true → x ≤ 2147483647#128 := by
    unfold x mask
    bv_decide
  unfold simdLaneSInt simdLaneUInt
  simp only [← show x = v &&& mask from rfl, clear]
  change -2147483648 ≤ (if x.getLsbD 31 then (x.toNat : Int) - 4294967296 else (x.toNat : Int)) ∧
    (if x.getLsbD 31 then (x.toNat : Int) - 4294967296 else (x.toNat : Int)) ≤ 2147483647
  simp [BitVec.le_def] at hi lo
  split
  · rename_i h
    have := hi h
    omega
  · rename_i h
    have := lo (by simpa using h)
    omega

def referenceHigh (p : Int) : Int :=
  if p = 4611686018427387904 then 2147483647
  else if p ≥ 0 then (p + 1073741824) / 2147483648
  else - ((-p + 1073741823) / 2147483648)

theorem laneHigh (a b : Int) (ha : -2147483648 ≤ a ∧ a ≤ 2147483647)
    (hb : -2147483648 ≤ b ∧ b ≤ 2147483647) :
    aslSignedSat 32 (aslRShr (2 * a * b) 32 true) =
      intToSimdLane 32 (referenceHigh (a*b)) := by
  unfold referenceHigh
  rw [saturatedHigh _ (productBound a b ha hb), Int.mul_assoc]
  let p := a*b
  let q := (2*p + 2147483648) / 4294967296
  change intToSimdLane 32 (if q > 2147483647 then 2147483647 else
      if q < -2147483648 then -2147483648 else q) = _
  congr 1
  unfold q p
  split
  · omega
  · split <;> omega

theorem rdmLow (a b : Vec) :
    (evalSimdThreeSameExt false true 2 22 a a b).map (· &&& mask) =
      .ok (intToSimdLane 32 (referenceHigh
        (simdLaneSInt 32 (a &&& mask) * simdLaneSInt 32 (b &&& mask)))) := by
  change Except.ok (ε := String) (zipSimdLanes false 32 a b (fun x y =>
    aslSignedSat 32 (aslRShr (2 * simdLaneSInt 32 x * simdLaneSInt 32 y) 32 true)) &&& mask) = _
  rw [lowZip]
  rw [laneHigh _ _ (laneBound a) (laneBound b)]
  simp [intToSimdLane, mask, BitVec.and_assoc]

def lowSigned (x : Vec) := simdLaneSInt 32 (x &&& mask)

theorem executeRdm (s : State) (word : BitVec 32) (m : BitVec 5)
    (h : decode word = some (.simdThreeSame false true 2 m 22 3 3)) :
    (decode word).map (fun i => (execInstWithSvc id i s).readVReg128 3 &&& mask) =
      some (intToSimdLane 32 (referenceHigh
        (lowSigned (s.readVReg128 3) * lowSigned (s.readVReg128 m)))) := by
  rw [h]
  have eq := rdmLow (s.readVReg128 3) (s.readVReg128 m)
  apply congrArg some
  exact Except.ok.inj eq

def runThree (s : State) (w1 w2 w3 : BitVec 32) : Option State := do
  let s := execInstWithSvc id (← decode w1) s
  let s := execInstWithSvc id (← decode w2) s
  return execInstWithSvc id (← decode w3) s

def highResult (s : State) (r m : BitVec 5) : BitVec 32 :=
  let input := (s.readReg32 (Reg.fromZRBits r)).zeroExtend 128
  (intToSimdLane 32 (referenceHigh
    (lowSigned input * lowSigned (s.readVReg128 m)))).truncate 32

theorem truncMask (v : Vec) : (v &&& mask).truncate 32 = v.truncate 32 := by
  unfold mask
  bv_decide

theorem highBlocks (s : State) :
    (runThree s 0x1e270223 0x2ea1b463 0x1e260071).map
      (·.readReg64 (Reg.fromZRBits 17)) = some ((highResult s 17 1).zeroExtend 64) ∧
    (runThree s 0x1e270243 0x2ea2b463 0x1e260072).map
      (·.readReg64 (Reg.fromZRBits 18)) = some ((highResult s 18 2).zeroExtend 64) ∧
    (runThree s 0x1e270223 0x2ea0b463 0x1e260071).map
      (·.readReg64 (Reg.fromZRBits 17)) = some ((highResult s 17 0).zeroExtend 64) := by
  have step (r m : BitVec 5) :=
    congrArg (fun v : Vec => v.truncate 32)
      (Except.ok.inj (rdmLow ((s.readReg32 (Reg.fromZRBits r)).zeroExtend 128) (s.readVReg128 m)))
  refine ⟨?_, ?_, ?_⟩
  · have h := step 17 1
    rw [truncMask] at h
    exact congrArg (fun v => some (v.zeroExtend 64)) h
  · have h := step 18 2
    rw [truncMask] at h
    exact congrArg (fun v => some (v.zeroExtend 64)) h
  · have h := step 17 0
    rw [truncMask] at h
    exact congrArg (fun v => some (v.zeroExtend 64)) h

abbrev X := BitVec 64

def shiftBody (x bias n : X) : X :=
  let wide := evalBitfield .W64 .SBFM 0 x 0 31
  let adjusted := (evalAddSub .W64 .SUB wide (shift64 x .LSR 31)).1
  let sum := (evalAddSub .W64 .ADD adjusted (shift64 bias .LSL 0)).1
  let shifted := shift64 sum .ASR n.toNat
  -- MOV is ORR with WZR followed by a 32-bit register write.
  let src := (shifted.truncate 32).zeroExtend 64
  let moved := ((0#64 ||| shiftVal .W32 src .LSL 0).truncate 32).zeroExtend 64
  (moved.truncate 32).zeroExtend 64

def runFive (s : State) (w1 w2 w3 w4 w5 : BitVec 32) : Option State := do
  let s ← runThree s w1 w2 w3
  let s := execInstWithSvc id (← decode w4) s
  return execInstWithSvc id (← decode w5) s

def shiftOutput (s : State) (r bias n : BitVec 5) :=
  shiftBody (s.readReg64 (.gpr r)) (s.readReg64 (.gpr bias)) (s.readReg64 (.gpr n))

theorem shiftBlocks (s : State) :
    (runFive s 0x93407e21 0xcb517c21 0x8b0b0021 0x9ac82821 0x2a0103f1).map
      (·.readReg64 (.gpr 17)) = some (shiftOutput s 17 11 8) ∧
    (runFive s 0x93407e41 0xcb527c21 0x8b0c0021 0x9ac92821 0x2a0103f2).map
      (·.readReg64 (.gpr 18)) = some (shiftOutput s 18 12 9) ∧
    (runFive s 0x93407e21 0xcb517c21 0x8b0d0021 0x9aca2821 0x2a0103f1).map
      (·.readReg64 (.gpr 17)) = some (shiftOutput s 17 13 10) := by
  exact ⟨rfl, rfl, rfl⟩

def referenceShift (x : BitVec 32) (n : X) : X :=
  let m := (1#32 <<< n) - 1
  let threshold := (m >>> 1) + (x >>> 31)
  let inc := if threshold < (x &&& m) then 1#32 else 0
  ((x.sshiftRight n.toNat) + inc).zeroExtend 64

theorem shiftCorrect (x : BitVec 32) (n : X) (lo : 0 < n) (hi : n < 32) :
    shiftBody (x.zeroExtend 64) (1#64 <<< (n-1)) n = referenceShift x n := by
  have small : n.toNat < 64 := by
    simp [BitVec.lt_def] at hi
    omega
  generalize h : (1#64 <<< (n-1)) = bias
  simp [shiftBody, evalBitfield, evalAddSub, AddWithCarry64, shiftVal, shift64, shift32,
    Nat.mod_eq_of_lt small, referenceShift]
  subst bias
  bv_decide

def runBranch (s : State) (w : BitVec 32) :=
  (decode w).map (fun i => execInstWithSvc id i s)

def skipOrContinue (s : State) (r : BitVec 5) :=
  if (s.readReg32 (.gpr r)).zeroExtend 64 == 0#64 then s.setPC (s.pc + 24)
  else s.advancePC

theorem branches (s : State) :
    (runBranch s 0x340000c8) = some (skipOrContinue s 8) ∧
    (runBranch s 0x340000c9) = some (skipOrContinue s 9) ∧
    (runBranch s 0x340000ca) = some (skipOrContinue s 10) := by
  exact ⟨rfl, rfl, rfl⟩

-- The incoming value is zero-extended by FMOV. The prologue supplies
-- the shift count and 2^(n-1) bias. A zero shift skips all five words.
theorem rounding (x : BitVec 32) (n : X) (hi : n < 32) :
    (if (n.truncate 32).zeroExtend 64 == 0#64 then x.zeroExtend 64
     else shiftBody (x.zeroExtend 64) (1#64 <<< (n-1)) n) = referenceShift x n := by
  split
  · have nz : n = 0 := by bv_decide
    subst n
    unfold referenceShift
    bv_decide
  · apply shiftCorrect _ _ _ hi
    bv_decide

end Tflm
