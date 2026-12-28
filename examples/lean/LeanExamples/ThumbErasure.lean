import NoCompiler.Core.RunBlocks
import NoCompiler.ISA.Armv7EM.Rel.Erasure

/-! A six-byte Thumb handoff. The secret word is in r0 and the four bytes
at r1. Only those bytes are writable. BX uses the Thumb bit in r2.
The single-run postcondition fixes the destination and erased values.
The two-run theorem observes the PC, every register and all memory.
The stronger state equality below comes from this particular program. -/
namespace LeanExamples.ThumbErasure
open NoCompiler NoCompiler.ISA.Armv7EM

def code : Code := ⟨0x1000, #[0x2000, 0x6008, 0x4710]⟩
def slot : Addr32 := 0x20000000
def perm : Perm32 := ⟨[], [⟨slot, 4⟩]⟩
def inside (s : State) := s.pc ∈ ([0x1000, 0x1002, 0x1004] : List Addr32)
abbrev step := Step .base code perm

def start (key : Word32) (mem : Addr32 → Byte) : State where
  regs := fun r => if r = 0 then key else if r = 1 then slot else if r = 2 then 0x1801 else 0
  pc := 0x1000
  flagN := false
  flagZ := false
  flagC := false
  flagV := false
  flagQ := false
  itState := 0
  mem := writeLE mem slot key.toNat 4

theorem secret_at_entry (key : Word32) (mem : Addr32 → Byte) :
    (start key mem).reg 0 = key ∧ read32 (start key mem).mem slot = key := by
  refine ⟨rfl, ?_⟩
  change BitVec.ofNat 32 (readLE (writeLE mem slot key.toNat 4) slot 4) = key
  rw [readLE_writeLE_same _ _ _ (by decide), Nat.mod_eq_of_lt key.isLt]
  simp

def terminal (mem : Addr32 → Byte) : State :=
  { start 0 mem with pc := 0x1800, flagZ := true }

def post (s t : State) :=
  t = terminal s.mem ∧ t.pc = 0x1800 ∧ t.reg 0 = 0 ∧
    ∀ a ∈ [slot, slot+1, slot+2, slot+3], t.mem a = 0

theorem handoff (key : Word32) (mem : Addr32 → Byte) :
    Core.Exec step inside (post (start key mem)) (start key mem) := by
  let s := start key mem
  let a := (((s.setReg 0 0).setNZC false true false).setPc 0x1002)
  let b := (a.setMem (writeLE a.mem slot 0 4)).setPc 0x1004
  let t := b.setPc 0x1800
  -- MOVS r0, #0
  have clear : step s a := by
    refine .exec (i := .movImm 0 0 true true none 2) rfl
      (by change code.instr 0x1000 = _; decide +kernel) ?_ ?_
    · simp [InstrOk,access,Profile.allowsFeature,Instr.feature,s,start,State.inITBlock]
    · simp [exec,Profile.allowsFeature,Instr.feature,itIllegal,spWriteGuard,State.advanceIT,
        State.inITBlock,State.setPc,State.setNZC,State.setReg,Reg4.pc,Instr.width,s,a,start]
  -- STR r0, [r1]
  have store : step a b := by
    refine .exec (i := .str .w 0 1 (.off 0) 2) rfl
      (by change code.instr 0x1002 = _; decide +kernel) ?_ ?_
    · simp [InstrOk,access,Profile.allowsFeature,Instr.feature,s,a,start,State.inITBlock,
        State.setPc,State.setNZC,State.setReg,Reg4.pc,State.reg,evalAddrMode,MemWidth.bytes]
      intro i hi
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp [Machine.Region.mem]
      omega
    · simp [exec,Profile.allowsFeature,Instr.feature,itIllegal,spWriteGuard,State.advanceIT,
        State.inITBlock,State.setPc,State.setNZC,State.setReg,Reg4.pc,Instr.width,s,a,b,start,
        State.setMem,State.reg,evalAddrMode,MemWidth.bytes,aligned32,slot]
  -- BX r2
  have jump : step b t := by
    refine .exec (i := .bx 2) rfl (by change code.instr 0x1004 = _; decide +kernel) ?_ ?_
    · simp [InstrOk,access,Profile.allowsFeature,Instr.feature,s,a,b,start,State.inITBlock,
        State.setPc,State.setMem,State.setNZC,State.setReg,Reg4.pc]
    · simp [exec,Profile.allowsFeature,Instr.feature,itIllegal,spWriteGuard,State.advanceIT,
        State.inITBlock,State.setPc,State.setNZC,State.setReg,Reg4.pc,s,a,b,t,start,
        State.setMem,State.reg,bxWritePC]
  have run : Core.Run step inside s t := by
    refine .step ?_ clear (.step ?_ store (.step ?_ jump (.done ?_)))
    all_goals simp [inside,s,a,b,t,State.setPc,start]
  refine Core.Run.exec (step := step) (inD := inside) (Q := post s) (fun _ _ _ _ => Step.det) run ?_
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp [t,b,a,s,start,terminal,State.setPc,State.setNZC,State.setMem,State.setReg,Reg4.pc]
    funext r
    split <;> simp_all
  intro p hp
  simp at hp
  rcases hp with rfl|rfl|rfl|rfl <;> simp [t,b,State.setPc,State.setMem,writeLE,slot]

def related (s t : State) :=
  ∃ mem k₁ k₂, s = start k₁ mem ∧ t = start k₂ mem

theorem same_terminal {s t : State} (h : related s t) : terminal s.mem = terminal t.mem := by
  obtain ⟨mem,k₁,k₂,rfl,rfl⟩ := h
  have eq : writeLE (writeLE mem slot k₁.toNat 4) slot 0 4 =
      writeLE (writeLE mem slot k₂.toNat 4) slot 0 4 := by
    funext x
    simp [writeLE]
    split <;> grind
  simp [terminal,start,eq]

def observed : Erasure.Observation := ⟨fun _ => True, fun _ => True⟩

theorem noninterference : Erasure.Noninterference step inside related observed := by
  apply Erasure.of_post (entry := fun s => ∃ k m, s = start k m) (post := post)
  · rintro _ ⟨k,m,rfl⟩
    exact handoff k m
  · rintro _ _ ⟨m,k₁,k₂,rfl,rfl⟩
    exact ⟨⟨k₁,m,rfl⟩,⟨k₂,m,rfl⟩⟩
  · intro _ _ u v h hu hv
    have eq : u = v := hu.1.trans ((same_terminal h).trans hv.1.symm)
    subst v
    exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end LeanExamples.ThumbErasure
