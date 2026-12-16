import NoCompiler.Deployment.Binding.RV64Placement
import NoCompiler.ISA.RV64.Rel.MixedBlock

/-! File-bound equivalence for mixed-width integer blocks. The existing RV64
symbolic lowering checks the effects of the scheduled instructions. -/
namespace NoCompiler.Deployment.Binding.RV64MixedBlock

open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Mixed
open NoCompiler.ISA.RV64.Rel

def schedule (image : Image) (pc : Word) : Nat → List MixedBlock.Row
  | 0 => []
  | fuel + 1 => match image.fetch pc with
    | none => []
    | some raw =>
      let next := decodeFetched raw >>= NoCompiler.Deployment.Analysis.ControlFlow.RV64.staticSuccs pc raw.1
      match next with
      | some [target] => ⟨pc, raw⟩ :: schedule image target fuel
      | _ => []

def plan (bytes : Array Byte) : List MixedBlock.Row :=
  schedule ⟨0, bytes⟩ 0 bytes.size

local instance (base : Word) (bytes : Array Byte) (pc : Word) :
    Decidable (RV64Placement.inside base bytes pc) :=
  inferInstanceAs (Decidable ((pc-base).toNat < bytes.size))

def checked (bytes : Array Byte) : Bool :=
  let image : Image := ⟨0, bytes⟩
  let rows := plan bytes
  let stop := BitVec.ofNat 64 bytes.size
  MixedBlock.first rows stop == 0 &&
    rows.all (fun row => decide (RV64Placement.inside 0 bytes row.pc)) &&
    MixedBlock.checked image.fetch stop rows &&
    !decide (RV64Placement.inside 0 bytes stop)

def result (bytes : Array Byte) : Option Side :=
  match MixedBlock.symbolic (plan bytes) (bytes.size * 16 + 1) (MixedBlock.blockSide 0) true with
  | .next next => some next.side
  | _ => none

def sameOutput (left right : Side) : Bool :=
  left.mem == right.mem && (List.range 32).all (fun r => left.regs r == right.regs r)

def equalEffects (left right : Array Byte) : Bool :=
  left.size == right.size &&
    (match result left, result right with
     | some l, some r => sameOutput l r
     | _, _ => false)

/-- Observable equality is stated on the original mixed-width machine states. -/
def Equivalent (l r : State) : Prop :=
  l.integer.pc = r.integer.pc ∧ l.integer.exit = r.integer.exit ∧ l.integer.trace = r.integer.trace ∧
    (∀ reg, l.integer.reg reg = r.integer.reg reg) ∧ l.integer.mem = r.integer.mem ∧
    l.fp = r.fp ∧ l.fcsr = r.fcsr ∧ l.resv = r.resv

def RunAt (base : Word) (bytes : Array Byte) :=
  Core.Run (Step ⟨base, bytes⟩ .top) (fun s => RV64Placement.inside base bytes s.integer.pc)

private def AuxEq (before after : State) : Prop :=
  before.integer.trace = after.integer.trace ∧ before.fp = after.fp ∧
    before.fcsr = after.fcsr ∧ before.resv = after.resv

private theorem AuxEq.symm {a b : State} (h : AuxEq a b) : AuxEq b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

private theorem AuxEq.trans {a b c : State} (h : AuxEq a b) (h' : AuxEq b c) : AuxEq a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

private theorem integerTrace {w : Width} {i : NoCompiler.ISA.RV64.Instr}
    {s t : NoCompiler.ISA.RV64.State} (h : execInteger w i s = some t) :
    s.trace = t.trace := by
  cases i <;> simp only [execInteger, NoCompiler.ISA.RV64.exec] at h
  all_goals try (split at h <;> try contradiction)
  all_goals try (split at h <;> try contradiction)
  all_goals try (split at h <;> try contradiction)
  all_goals try simp only [Option.map_some, Option.map_none] at h
  all_goals try contradiction
  all_goals
    cases Option.some.inj h
    simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setMem,
      NoCompiler.ISA.RV64.State.setReg]
  all_goals split <;> rfl

private theorem rowHasInteger {image : Image} {rows : List MixedBlock.Row} {stop pc : Word}
    {raw : Width × BitVec 32} (checked : MixedBlock.checked image.fetch stop rows = true)
    (atRow : pc ∈ rows.map MixedBlock.Row.pc) (fetch : image.fetch pc = some raw) :
    ∃ i, decodeFetched raw = some (.integer i) := by
  induction rows with
  | nil => cases atRow
  | cons row rest ih =>
    simp only [MixedBlock.checked, Bool.and_eq_true, beq_iff_eq] at checked
    rcases List.mem_cons.mp atRow with head | tail
    · obtain ⟨⟨read, code⟩, _⟩ := checked
      rw [head] at fetch
      cases Option.some.inj (read.symm.trans fetch)
      split at code
      · rename_i i decoded
        exact ⟨i, decoded⟩
      · contradiction
    · exact ih checked.2 tail

private theorem preserveAux {image : Image} {rows : List MixedBlock.Row} {stop : Word} {s t : State}
    (ok : MixedBlock.checked image.fetch stop rows = true)
    (path : Core.Steps (Step image .top) (fun u => u.integer.pc ∈ rows.map MixedBlock.Row.pc) s t) :
    AuxEq s t := by
  induction path with
  | refl => exact ⟨rfl,rfl,rfl,rfl⟩
  | step active one _ ih =>
    refine AuxEq.trans ?_ ih
    cases one with
    | @exec raw op read decode _ _ executed =>
      obtain ⟨i, decoded⟩ := rowHasInteger ok active read
      cases Option.some.inj (decode.symm.trans decoded)
      simp only [exec, Option.map_eq_some_iff] at executed
      obtain ⟨after, result, rfl⟩ := executed
      exact ⟨integerTrace result,rfl,rfl,rfl⟩

private theorem verifiedRun {bytes : Array Byte} {side : Side} {s t : State}
    (ok : checked bytes = true) (found : result bytes = some side)
    (entry : s.integer.pc = 0) (live : s.integer.exit = none)
    (run : RunAt 0 bytes s t) :
    t.integer.pc = BitVec.ofNat 64 bytes.size ∧ t.integer.exit = none ∧
      (∀ k, k < 32 → regN t.integer k = (side.regs k).W (MixedBlock.blockEnv s.integer)) ∧
      t.integer.mem = side.mem.M (MixedBlock.blockEnv s.integer) ∧ AuxEq s t := by
  simp only [checked, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨start, within⟩, scheduleOK⟩, done⟩ := ok
  have covered (u : State) (active : u.integer.pc ∈ (plan bytes).map MixedBlock.Row.pc) :
      RV64Placement.inside 0 bytes u.integer.pc := by
    obtain ⟨row, member, eq⟩ := List.mem_map.mp active
    rw [← eq]
    exact of_decide_eq_true (List.all_eq_true.mp within row member)
  obtain ⟨n, numbered⟩ := Core.Run.toN run
  have atStart : s.integer.pc = MixedBlock.first (plan bytes) (BitVec.ofNat 64 bytes.size) :=
    entry.trans start.symm
  obtain ⟨endpoint, _, _, pc, _, path, _, suffix⟩ :=
    MixedBlock.lower_prefix scheduleOK atStart covered numbered
  have aux := preserveAux scheduleOK path
  have finalState := Core.Run.N.final suffix (fun h => done (pc ▸ h))
  have witness : MixedBlock.confirms (plan bytes) (bytes.size * 16 + 1)
      (MixedBlock.first (plan bytes) (BitVec.ofNat 64 bytes.size)) (sameOutput side) true = true := by
    rw [start]
    unfold result at found
    unfold MixedBlock.confirms
    split at found
    · rename_i q atQ
      rw [atQ]
      change sameOutput side q.side = true
      rw [Option.some.inj found]
      simp [sameOutput]
    · contradiction
  obtain ⟨b, _, observed, atPc, observedOK, rep, tail⟩ :=
    MixedBlock.replayWith true scheduleOK atStart live covered witness numbered
  have eq := Core.Run.N.final tail (fun h => done (atPc ▸ h))
  rw [← eq] at rep
  rw [← finalState] at aux
  obtain ⟨_, status, regs, _, mem, _⟩ := rep
  have eqMem : side.mem = observed.mem := beq_iff_eq.mp (Bool.and_eq_true_iff.mp observedOK).1
  refine ⟨eq.symm ▸ atPc, status, ?_, ?_, aux⟩
  · intro k hk
    have terms := List.all_eq_true.mp (Bool.and_eq_true_iff.mp observedOK).2 k (List.mem_range.mpr hk)
    rw [beq_iff_eq.mp terms]
    exact regs k hk
  · rw [eqMem]
    exact mem

/-- The canonical symbolic replay proves the same integer and auxiliary
effects at the common fallthrough, without requiring the programs to have
the same instruction count or the same instruction widths. -/
theorem canonical {left right : Array Byte}
    (okL : checked left = true) (okR : checked right = true)
    (effects : equalEffects left right = true) :
    Core.PartialEquiv (Step ⟨0,left⟩ .top) (fun s => RV64Placement.inside 0 left s.integer.pc)
      (Step ⟨0,right⟩ .top) (fun s => RV64Placement.inside 0 right s.integer.pc) id id
      (fun s => s.integer.pc = 0 ∧ s.integer.exit = none) (fun _ => Equivalent) := by
  intro s l r ⟨entry, live⟩ hl hr
  unfold equalEffects at effects
  have equalSize := beq_iff_eq.mp (Bool.and_eq_true_iff.mp effects).1
  have observed := (Bool.and_eq_true_iff.mp effects).2
  cases ls : result left with
  | none => rw [ls] at observed; contradiction
  | some ls =>
    cases rs : result right with
    | none => rw [ls, rs] at observed; contradiction
    | some rs =>
      rw [ls, rs] at observed
      obtain ⟨lPc, lExit, lRegs, lMem, lAux⟩ := verifiedRun okL ls entry live hl
      obtain ⟨rPc, rExit, rRegs, rMem, rAux⟩ := verifiedRun okR rs entry live hr
      have aux := lAux.symm.trans rAux
      have eqMem := beq_iff_eq.mp (Bool.and_eq_true_iff.mp observed).1
      refine ⟨lPc.trans (equalSize ▸ rPc.symm), lExit.trans rExit.symm, aux.1, ?_,
        ?_, aux.2.1, aux.2.2.1, aux.2.2.2⟩
      · intro reg
        have h := reg.isLt
        have beq := List.all_eq_true.mp (Bool.and_eq_true_iff.mp observed).2 reg.val
          (List.mem_range.mpr h)
        have regEq := (lRegs _ h).trans ((congrArg (fun t : Tm => t.W (MixedBlock.blockEnv s.integer))
          (beq_iff_eq.mp beq)).trans (rRegs _ h).symm)
        simpa [regN, h] using regEq
      · rw [lMem, rMem, eqMem]

theorem placed (base : Word) {left right : Array Byte}
    (alignedBase : aligned base 2) (alignedNeg : aligned (-base) 2)
    (fitsL : base.toNat + left.size ≤ 2^64) (fitsR : base.toNat + right.size ≤ 2^64)
    (safeL : RV64Placement.positionIndependent left = true)
    (safeR : RV64Placement.positionIndependent right = true)
    (okL : checked left = true) (okR : checked right = true)
    (effects : equalEffects left right = true)
    (s l r : State) (entry : s.integer.pc = base) (live : s.integer.exit = none)
    (hl : RunAt base left s l) (hr : RunAt base right s r) : Equivalent l r := by
  have origin : (shiftMixedPc (-base) s).integer.pc = 0 := by
    change s.integer.pc + -base = 0
    rw [entry]
    bv_omega
  obtain ⟨pc, exit, trace, regs, mem, fp, fcsr, resv⟩ :=
    RV64Placement.checkedBytesAtPlacement base left right alignedBase alignedNeg fitsL fitsR
      safeL safeR (canonical okL okR effects) s l r ⟨origin, live⟩ hl hr
  refine ⟨?_, exit, trace, regs, mem, fp, fcsr, resv⟩
  change l.integer.pc + -base = r.integer.pc + -base at pc
  bv_omega

/-- Statically retain the incoming x1 in the block's symbolic result. -/
def preservesLink (bytes : Array Byte) : Bool :=
  (result bytes).any fun side => side.regs 1 == .var 63

/-- A placed block lands at its checked fallthrough with the original x1. -/
theorem placedLink (base : Word) {bytes : Array Byte}
    (alignedBase : aligned base 2) (alignedNeg : aligned (-base) 2)
    (fits : base.toNat + bytes.size ≤ 2^64) (safe : RV64Placement.positionIndependent bytes = true)
    (ok : checked bytes = true) (kept : preservesLink bytes = true)
    {s t : State} (entry : s.integer.pc = base) (live : s.integer.exit = none)
    (run : RunAt base bytes s t) :
    t.integer.pc = base + BitVec.ofNat 64 bytes.size ∧
      t.integer.reg Reg.ra = s.integer.reg Reg.ra ∧ t.integer.exit = none := by
  have origin : (shiftMixedPc (-base) s).integer.pc = 0 := by
    change s.integer.pc + -base = 0
    rw [entry]
    bv_omega
  have transported := RV64Placement.runAtZero base bytes alignedBase alignedNeg fits safe run
  unfold preservesLink at kept
  cases found : result bytes with
  | none => rw [found] at kept; contradiction
  | some side =>
    rw [found] at kept
    change (side.regs 1 == .var 63) = true at kept
    obtain ⟨pc, exit, regs, _, _⟩ := verifiedRun ok found origin live transported
    change t.integer.pc + -base = BitVec.ofNat 64 bytes.size at pc
    refine ⟨by bv_omega, ?_, exit⟩
    have ra := regs 1 (by decide)
    rw [beq_iff_eq.mp kept] at ra
    exact ra

end NoCompiler.Deployment.Binding.RV64MixedBlock
