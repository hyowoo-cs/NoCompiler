import NoCompiler.ISA.AArch64.Lowering.Memory

namespace NoCompiler.ISA.AArch64.Lowering

open Machine

def structureInc (bytes : Nat) (rm : BitVec 5) : Exp :=
  if rm = 31#5 then .lit (BitVec.ofNat 64 bytes) else read (Arm64.Reg.fromZRBits rm)

def structureWriteback (rn : Arm64.Reg) (post : Bool) (rm : BitVec 5) (bytes : Nat) : List Op :=
  if post then write rn (.bin .add (read rn) (structureInc bytes rm)) else []

def replicateLoad (q : Bool) (size : BitVec 2) (rn : Arm64.Reg) (post : Bool)
    (rm vt : BitVec 5) : List Op :=
  let sz := Arm64.MemWidth.ofBits size
  [.guard (spAligned rn), .load .scratch (accessSize sz) (read rn),
   .opaque (.replicate q sz vt) [] [.scratch], .setReg .scratch (.lit 0)] ++
    (structureWriteback rn post rm sz.bytes ++ [.setPc nextPc])

def applyStructureWriteback (s base : Arm64.State) (rn : Arm64.Reg)
    (post : Bool) (rm : BitVec 5) (bytes : Nat) : Arm64.State :=
  if post then
    let inc := if rm == 31#5 then BitVec.ofNat 64 bytes else base.readReg64 (Arm64.Reg.fromZRBits rm)
    s.writeReg64 rn (base.readReg64 rn + inc)
  else s

theorem run_structureWriteback (s base : Arm64.State) (rn : Arm64.Reg) (post : Bool)
    (rm : BitVec 5) (bytes : Nat) (he : ∀ r, s.readReg64 r = base.readReg64 r) :
    MOp.run sem (structureWriteback rn post rm bytes) (view s) =
      (.ok (view (applyStructureWriteback s base rn post rm bytes)), []) := by
  cases post <;> simp only [structureWriteback, applyStructureWriteback, Bool.false_eq_true,
    ↓reduceIte, MOp.run_nil, run_write, VExp.eval, BinOp.eval, eval_read, he]
  by_cases h : rm = 31#5 <;> simp [structureInc, h, VExp.eval, he]

private theorem run_replica (s : Arm64.State) (q : Bool) (sz : Arm64.MemWidth)
    (vt : BitVec 5) (v : Word) :
    let t := s.writeVReg128 vt (replicated q sz v)
    MOp.run sem [.opaque (.replicate q sz vt) [] [.scratch], .setReg .scratch (.lit 0)]
      ((view s).setReg .scratch v) = (.ok (view t), []) := by
  have h (x : Word) : ((view s).setReg .scratch x).reg .scratch = x := by simp [MState.setReg]
  simp only [MOp.run_cons, MOp.exec1, MOp.step, List.map_cons, List.map_nil,
    MState.setRegs, List.headD_cons, h, sem, seqR, MOp.run_nil, VExp.eval,
    List.append_nil]
  change (Out.ok (((view (s.writeVReg128 vt (replicated q sz v))).setReg .scratch v).setReg .scratch 0), []) = _
  simp only [clear_scratch]

theorem run_replicateLoad (s : Arm64.State) (q : Bool) (size : BitVec 2) (rn : Arm64.Reg)
    (post : Bool) (rm vt : BitVec 5) :
    let sz := Arm64.MemWidth.ofBits size
    let ea := s.readReg64 rn
    MOp.run sem (replicateLoad q size rn post rm vt) (view s) =
      if Arm64.checkRegSPAligned s rn && s.mem.canRead ea sz.bytes then
        (.ok (view (NoCompiler.ISA.AArch64.exec (.simdLd1r q size rn post rm vt) s)), [.rd ea sz.bytes])
      else (.fault, if Arm64.checkRegSPAligned s rn then [.rd ea sz.bytes] else []) := by
  simp only [replicateLoad, List.cons_append, List.nil_append, MOp.run_cons _ (.guard _),
    MOp.exec1, MOp.step, eval_spAligned]
  by_cases hs : Arm64.checkRegSPAligned s rn = true
  · simp only [hs, Bool.true_and, ↓reduceIte, seqR, List.nil_append]
    rw [MOp.run_cons, run_load_one, eval_read]
    by_cases hp : s.mem.canRead (s.readReg64 rn) (Arm64.MemWidth.ofBits size).bytes = true
    · simp only [hp, ↓reduceIte, seqR]
      have hnext := MOp.run_append sem
        [.opaque (.replicate q (.ofBits size) vt) [] [.scratch], .setReg .scratch (.lit 0)]
        (structureWriteback rn post rm (Arm64.MemWidth.ofBits size).bytes ++ [.setPc nextPc])
        ((view s).setReg .scratch (s.mem.readSized (.ofBits size) false (s.readReg64 rn)))
      have hwb (v : BitVec 128) := run_structureWriteback (s.writeVReg128 vt v) s rn post rm
        (Arm64.MemWidth.ofBits size).bytes (fun r => by cases r <;> rfl)
      simp only [run_replica, MOp.run_append sem (structureWriteback rn post rm _),
        hwb, seqR, List.nil_append, run_pc] at hnext
      simp only [List.cons_append, List.nil_append] at hnext
      rw [hnext]
      simp only [List.append_nil]
      cases post <;>
        simp [NoCompiler.ISA.AArch64.exec, Arm64.execInstWithSvc, hs, hp, replicated, applyStructureWriteback] <;> rfl
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte, seqR]
  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, seqR]

/-! ## `ld1` of one lane -/

/-- The element size of a single-lane transfer, as upstream's. -/
def laneSize (opcode : BitVec 3) (size : BitVec 2) : Arm64.MemWidth :=
  let opcHi := opcode.extractLsb' 1 2
  if opcHi == 0#2 then .B8
  else if opcHi == 1#2 then .H16
  else if size.extractLsb' 0 1 == 0#1 then .W32
  else .X64

theorem laneSize_bytes (opcode : BitVec 3) (size : BitVec 2) :
    (laneSize opcode size).bytes = laneBytes opcode size := by
  unfold laneSize laneBytes
  simp only []
  by_cases h1 : (BitVec.extractLsb' 1 2 opcode == 0#2) = true <;>
  by_cases h2 : (BitVec.extractLsb' 1 2 opcode == 1#2) = true <;>
  by_cases h3 : (BitVec.extractLsb' 0 1 size == 0#1) = true <;>
  simp [h1, h2, h3, Arm64.MemWidth.bytes]

def laneLoad (q : Bool) (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2) (rn : Arm64.Reg)
    (post : Bool) (rm vt : BitVec 5) : List Op :=
  let sz := laneSize opcode size
  [.guard (spAligned rn), .load .scratch (accessSize sz) (read rn),
   .opaque (.insertLane sz (Arm64.simdLdSt1SingleLaneIdx q opcode sBit size) vt) [] [.scratch],
   .setReg .scratch (.lit 0)] ++
    (structureWriteback rn post rm sz.bytes ++ [.setPc nextPc])

private theorem run_insert (s : Arm64.State) (sz : Arm64.MemWidth) (idx : Nat)
    (vt : BitVec 5) (v : Word) :
    let t := s.writeVReg128 vt (Arm64.setSimdLane (s.readVReg128 vt) (sz.bytes * 8) idx (v.zeroExtend 128))
    MOp.run sem [.opaque (.insertLane sz idx vt) [] [.scratch], .setReg .scratch (.lit 0)]
      ((view s).setReg .scratch v) = (.ok (view t), []) := by
  have h (x : Word) : ((view s).setReg .scratch x).reg .scratch = x := by simp [MState.setReg]
  simp only [MOp.run_cons, MOp.exec1, MOp.step, List.map_cons, List.map_nil,
    MState.setRegs, List.headD_cons, h, sem, seqR, MOp.run_nil, VExp.eval,
    List.append_nil]
  change (Out.ok (((view (s.writeVReg128 vt _)).setReg .scratch v).setReg .scratch 0), []) = _
  simp only [clear_scratch]
  rfl

theorem run_laneLoad (s : Arm64.State) (q : Bool) (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2)
    (rn : Arm64.Reg) (post : Bool) (rm vt : BitVec 5)
    (hv : Arm64.validSimdLdSt1Single opcode sBit size = true) :
    let sz := laneSize opcode size
    let ea := s.readReg64 rn
    MOp.run sem (laneLoad q opcode sBit size rn post rm vt) (view s) =
      if Arm64.checkRegSPAligned s rn && s.mem.canRead ea sz.bytes then
        (.ok (view (NoCompiler.ISA.AArch64.exec
          (.simdLdSt1Single true q post rm opcode sBit size rn vt) s)), [.rd ea sz.bytes])
      else (.fault, if Arm64.checkRegSPAligned s rn then [.rd ea sz.bytes] else []) := by
  simp only [laneLoad, List.cons_append, List.nil_append, MOp.run_cons _ (.guard _),
    MOp.exec1, MOp.step, eval_spAligned]
  by_cases hs : Arm64.checkRegSPAligned s rn = true
  · simp only [hs, Bool.true_and, ↓reduceIte, seqR, List.nil_append]
    rw [MOp.run_cons, run_load_one, eval_read]
    by_cases hp : s.mem.canRead (s.readReg64 rn) (laneSize opcode size).bytes = true
    · simp only [hp, ↓reduceIte, seqR]
      have hnext := MOp.run_append sem
        [.opaque (.insertLane (laneSize opcode size) (Arm64.simdLdSt1SingleLaneIdx q opcode sBit size) vt) [] [.scratch],
          .setReg .scratch (.lit 0)]
        (structureWriteback rn post rm (laneSize opcode size).bytes ++ [.setPc nextPc])
        ((view s).setReg .scratch (s.mem.readSized (laneSize opcode size) false (s.readReg64 rn)))
      have hwb (v : BitVec 128) := run_structureWriteback (s.writeVReg128 vt v) s rn post rm
        (laneSize opcode size).bytes (fun r => by cases r <;> rfl)
      simp only [run_insert, MOp.run_append sem (structureWriteback rn post rm _),
        hwb, seqR, List.nil_append, run_pc] at hnext
      simp only [List.cons_append, List.nil_append] at hnext
      rw [hnext]
      simp only [List.append_nil]
      cases post <;>
      by_cases h1 : BitVec.extractLsb' 1 2 opcode = 0#2 <;>
      by_cases h2 : BitVec.extractLsb' 1 2 opcode = 1#2 <;>
      by_cases h3 : BitVec.extractLsb' 0 1 size = 0#1 <;>
      simp (config := { decide := true }) only [laneSize, h1, h2, h3, beq_iff_eq, ↓reduceIte,
        Arm64.MemWidth.bytes] at hp ⊢ <;>
      simp [NoCompiler.ISA.AArch64.exec, Arm64.execInstWithSvc, hv, hs, hp, h1, h2, h3,
        applyStructureWriteback] <;> rfl
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte, seqR]
  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, seqR]

end NoCompiler.ISA.AArch64.Lowering
