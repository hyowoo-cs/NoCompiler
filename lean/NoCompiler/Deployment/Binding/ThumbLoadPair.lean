import NoCompiler.Deployment.Binding.ThumbObject
import NoCompiler.ISA.Armv7EM.Rel.Spec
import NoCompiler.Core.Refine

/-! The FilterbankSqrt load pair, with its entry PC left universally quantified. -/
namespace NoCompiler.Deployment.Binding.ThumbLoadPair

open NoCompiler.ISA.Armv7EM
open NoCompiler.ISA.Armv7EM.Rel
open Reg4

def original (base : Addr32) : Code := ⟨base, #[0xf857, 0x0f08, 0x6879]⟩
def patched (base : Addr32) : Code := ⟨base, #[0xe9f7, 0x0102, 0xbf00]⟩

private theorem instr_shift (base : Addr32) (hs : Array Halfword) (off : Addr32)
    (hb : base.getLsbD 0 = false) (ho : off.getLsbD 0 = false) :
    (⟨base, hs⟩ : Code).instr (base + off) = (⟨0#32, hs⟩ : Code).instr off := by
  unfold Code.instr
  rw [ThumbObject.fetchRaw_at_offset base hs off hb ho]

private theorem instr_original0 (base : Addr32) (even : base.getLsbD 0 = false) :
    (original base).instr base = some (.ldr .w false r0 r7 (.pre 8) 4) := by
  have shift := instr_shift base #[0xf857, 0x0f08, 0x6879] 0#32 even (by decide)
  rw [BitVec.add_zero] at shift
  change (original base).instr base = _
  rw [show (original base).instr base = (original 0#32).instr 0#32 from shift]
  decide

private theorem instr_original4 (base : Addr32) (even : base.getLsbD 0 = false) :
    (original base).instr (base + 4#32) = some (.ldr .w false r1 r7 (.off 4) 2) := by
  rw [show (original base).instr (base + 4#32) = (original 0#32).instr 4#32 from
    instr_shift base #[0xf857, 0x0f08, 0x6879] 4#32 even (by decide)]
  decide

private theorem instr_patched0 (base : Addr32) (even : base.getLsbD 0 = false) :
    (patched base).instr base = some (.ldrd r0 r1 r7 (.pre 8)) := by
  have shift := instr_shift base #[0xe9f7, 0x0102, 0xbf00] 0#32 even (by decide)
  rw [BitVec.add_zero] at shift
  rw [show (patched base).instr base = (patched 0#32).instr 0#32 from shift]
  decide

private theorem instr_patched4 (base : Addr32) (even : base.getLsbD 0 = false) :
    (patched base).instr (base + 4#32) = some (.nop 2) := by
  rw [show (patched base).instr (base + 4#32) = (patched 0#32).instr 4#32 from
    instr_shift base #[0xe9f7, 0x0102, 0xbf00] 4#32 even (by decide)]
  decide

private abbrev prof := Profile.withDsp
def domain (base : Addr32) : Dom32 := [(base, 6)]

private def afterFirst (s : State) : State :=
  let a := s.reg r7 + 8#32
  ((s.setReg r7 a).setReg r0 (read32 s.mem a)).setPc (s.pc + 4#32)

private def finalState (s : State) : State :=
  let a := s.reg r7 + 8#32
  ((afterFirst s).setReg r1 (read32 s.mem (a + 4#32))).setPc (s.pc + 6#32)

private theorem one_not_pc : (1 : Reg4) ≠ pc := by decide
private theorem one_not_sp : (1 : Reg4) ≠ sp := by decide

private theorem initial_step (s : State) (it : s.itState = 0#8)
    (ha : aligned32 (s.reg r7 + 8#32) 4) :
    exec prof (.ldr .w false r0 r7 (.pre 8) 4) s = some (afterFirst s) := by
  simp [aligned32, State.reg, BitVec.add_assoc] at ha
  simp [exec, Instr.width, one_not_pc, one_not_sp, State.reg, prof, Instr.feature, Profile.allowsFeature, itIllegal, State.inITBlock, it,
    spWriteGuard, spWriteOk, evalAddrMode, aligned32, ha, MemWidth.bytes, loadMemVal,
    State.advanceIT, State.setPc, State.setReg, afterFirst]

private theorem second_step (s : State) (it : s.itState = 0#8)
    (ha : aligned32 (s.reg r7 + 8#32 + 4#32) 4) :
    exec prof (.ldr .w false r1 r7 (.off 4) 2) (afterFirst s) = some (finalState s) := by
  simp [aligned32, State.reg, BitVec.add_assoc] at ha
  simp [exec, Instr.width, one_not_pc, one_not_sp, State.reg, prof, Instr.feature, Profile.allowsFeature, itIllegal, State.inITBlock, it,
    spWriteGuard, spWriteOk, evalAddrMode, aligned32, ha, MemWidth.bytes, loadMemVal,
    State.advanceIT, State.setPc, State.setReg, State.reg, afterFirst, finalState, BitVec.add_assoc]

private def afterPair (s : State) : State := (finalState s).setPc (s.pc + 4#32)

private theorem pair_step (s : State) (it : s.itState = 0#8)
    (ha : aligned32 (s.reg r7 + 8#32) 4) :
    exec prof (.ldrd r0 r1 r7 (.pre 8)) s = some (afterPair s) := by
  simp [aligned32, State.reg, BitVec.add_assoc] at ha
  simp [exec, Instr.width, one_not_pc, one_not_sp, State.reg, prof, Instr.feature, Profile.allowsFeature, itIllegal, State.inITBlock, it,
    spWriteGuard, evalDualMode, aligned32, ha, State.advanceIT, State.setPc, State.setReg,
    afterFirst, afterPair, finalState]

private theorem pad_step (s : State) (it : s.itState = 0#8) :
    exec prof (.nop 2) (afterPair s) = some (finalState s) := by
  simp [exec, Instr.width, one_not_pc, one_not_sp, State.reg, prof, Instr.feature, Profile.allowsFeature, itIllegal, State.inITBlock, it,
    spWriteGuard, State.advanceIT, State.setPc, State.setReg, afterFirst, afterPair, finalState,
    BitVec.add_assoc]

private theorem permission (i : Instr) (s : State) (it : s.itState = 0#8)
    (feature : prof.allowsFeature i.feature = true)
    (kind : (∃ w sign rt rn mode width, i = .ldr w sign rt rn mode width) ∨
      (∃ rt rt2 rn mode, i = .ldrd rt rt2 rn mode) ∨ (∃ width, i = .nop width)) :
    InstrOk prof Perm32.top i s := by
  rcases kind with ⟨w, sign, rt, rn, mode, width, rfl⟩ |
    ⟨rt, rt2, rn, mode, rfl⟩ | ⟨width, rfl⟩ <;>
    simp [InstrOk, access, feature, State.inITBlock, it, Perm32.top_canRead]

private theorem inStart (s : State) (live : s.halted = false) :
    InD (domain s.pc) s := by
  simp [InD, domain, NoCompiler.Machine.Dom.mem, live, -BitVec.toNat_sub]

private theorem inNext (s : State) (live : s.halted = false) :
    InD (domain s.pc) (afterFirst s) ∧ InD (domain s.pc) (afterPair s) := by
  have offset : s.pc + 4#32 - s.pc = 4#32 := by bv_decide
  simp [InD, domain, NoCompiler.Machine.Dom.mem, afterFirst, finalState, afterPair, State.setPc,
    State.setReg, one_not_pc, offset, live, -BitVec.toNat_sub, -BitVec.toNat_add]

private theorem outsideFinal (s : State) : ¬ InD (domain s.pc) (finalState s) := by
  have offset : s.pc + 6#32 - s.pc = 6#32 := by bv_decide
  simp [InD, domain, NoCompiler.Machine.Dom.mem, afterFirst, finalState, State.setPc,
    State.setReg, one_not_pc, offset, -BitVec.toNat_sub, -BitVec.toNat_add]

private theorem runs (s : State) (live : s.halted = false) (it : s.itState = 0#8)
    (even : s.pc.getLsbD 0 = false)
    (h4 : aligned32 (s.reg r7 + 8#32) 4) (h8 : aligned32 (s.reg r7 + 8#32 + 4#32) 4) :
    Run prof (original s.pc) (domain s.pc) s (finalState s) ∧
    Run prof (patched s.pc) (domain s.pc) s (finalState s) := by
  have l1 : Step prof (original s.pc) Perm32.top s (afterFirst s) :=
    .exec live (instr_original0 s.pc even) (permission _ s it (by decide)
      (.inl ⟨.w, false, r0, r7, .pre 8, 4, rfl⟩)) (initial_step s it h4)
  have l2 : Step prof (original s.pc) Perm32.top (afterFirst s) (finalState s) :=
    .exec (by simpa [afterFirst, State.setReg, State.setPc, one_not_pc] using live)
      (by simpa [afterFirst, State.setReg, State.setPc, one_not_pc] using instr_original4 s.pc even)
      (permission _ _ (by simpa [afterFirst, State.setReg, State.setPc, one_not_pc] using it) (by decide)
        (.inl ⟨.w, false, r1, r7, .off 4, 2, rfl⟩)) (second_step s it h8)
  have r1 : Step prof (patched s.pc) Perm32.top s (afterPair s) :=
    .exec live (instr_patched0 s.pc even) (permission _ s it (by decide)
      (.inr (.inl ⟨r0, r1, r7, .pre 8, rfl⟩))) (pair_step s it h4)
  have r2 : Step prof (patched s.pc) Perm32.top (afterPair s) (finalState s) :=
    .exec (by simpa [afterPair, finalState, afterFirst, State.setReg, State.setPc, one_not_pc] using live)
      (by simpa [afterPair, State.setPc, one_not_pc] using instr_patched4 s.pc even)
      (permission _ _ (by simpa [afterPair, finalState, afterFirst, State.setReg, State.setPc, one_not_pc] using it)
        (by decide) (.inr (.inr ⟨2, rfl⟩))) (pad_step s it)
  exact ⟨.step (inStart s live) l1 (.step (inNext s live).1 l2 (.done (outsideFinal s))),
    .step (inStart s live) r1 (.step (inNext s live).2 r2 (.done (outsideFinal s)))⟩

private theorem detFor (code : Code) (base : Addr32) :
    Core.Det (Step prof code Perm32.top) (InD (domain base)) :=
  fun _ _ _ _ h₁ h₂ => Step.det h₁ h₂

/-- At every even Thumb placement, the two object code slices produce the same final state. -/
theorem equivalent (base : Addr32) (even : base.getLsbD 0 = false)
    (s l r : State) (pc : s.pc = base) (live : s.halted = false) (it : s.itState = 0#8)
    (h4 : aligned32 (s.reg r7 + 8#32) 4) (h8 : aligned32 (s.reg r7 + 8#32 + 4#32) 4)
    (left : Run prof (original base) (domain base) s l)
    (right : Run prof (patched base) (domain base) s r) : l = r := by
  subst base
  obtain ⟨hl, hr⟩ := runs s live it even h4 h8
  have eql := Core.Run.det (detFor (original s.pc) s.pc) left hl
  have eqr := Core.Run.det (detFor (patched s.pc) s.pc) right hr
  exact eql.trans eqr.symm

/-- The two directly bound ET_REL slices produce the same state at every common
    executable placement. Relocation fields outside either checked slice may take
    any value. The alignment hypotheses come from the instructions' word loads. -/
theorem deployed {fileL fileR : ByteArray} {indexL indexR offL offR placeL placeR : Nat}
    {secL secR : ThumbObject.Section} {base : Addr32} {s l r : State}
    {memL memR : Addr32 → Byte}
    (parseL : ThumbObject.parse fileL indexL = some secL)
    (parseR : ThumbObject.parse fileR indexR = some secR)
    (bytesL : ThumbObject.check secL offL (thumbBytes offL (original base)).bytes = true)
    (bytesR : ThumbObject.check secR offR (thumbBytes offR (patched base)).bytes = true)
    (placedL : ThumbObject.Holds secL placeL memL)
    (placedR : ThumbObject.Holds secR placeR memR)
    (baseL : base = BitVec.ofNat 32 (placeL + offL))
    (baseR : base = BitVec.ofNat 32 (placeR + offR))
    (even : base.getLsbD 0 = false)
    (pc : s.pc = base) (live : s.halted = false) (it : s.itState = 0#8)
    (h4 : aligned32 (s.reg r7 + 8#32) 4) (h8 : aligned32 (s.reg r7 + 8#32 + 4#32) 4)
    (left : Run prof (original base) (domain base) s l)
    (right : Run prof (patched base) (domain base) s r) :
    (original base).Loaded memL ∧ (patched base).Loaded memR ∧ l = r :=
  ⟨ThumbObject.loaded parseL bytesL placedL baseL,
    ThumbObject.loaded parseR bytesR placedR baseR,
    equivalent base even s l r pc live it h4 h8 left right⟩

end NoCompiler.Deployment.Binding.ThumbLoadPair
