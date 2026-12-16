import NoCompiler.Deployment.Link.Relocatable
import NoCompiler.ISA.Armv7EM.Rel.Spec
import Std.Tactic.BVDecide

/-! Execution of a linked Thumb-2 BL to a Thumb callee. -/
namespace NoCompiler.Deployment.Link.ThumbCall

open NoCompiler.ISA.Armv7EM
open NoCompiler.Deployment.Link.Relocatable (patchWord)

def word (delta : BitVec 25) : BitVec 32 :=
  patchWord .thumbCall 0xd000f000 (delta.signExtend 64)

def first (delta : BitVec 25) : Halfword := (word delta).extractLsb' 0 16

def second (delta : BitVec 25) : Halfword := (word delta).extractLsb' 16 16

private theorem word_eq (delta : BitVec 25) :
    word delta =
      let d := (delta.signExtend 64).setWidth 32
      let s := (d >>> 24) &&& 1
      let i1 := (d >>> 23) &&& 1
      let i2 := (d >>> 22) &&& 1
      let j1 := ~~~(i1 ^^^ s) &&& 1
      let j2 := ~~~(i2 ^^^ s) &&& 1
      let imm10 := (d >>> 12) &&& 0x3ff
      let imm11 := (d >>> 1) &&& 0x7ff
      0xd000f000 ||| (((s <<< 10) ||| imm10 ||| (j1 <<< 29) ||| (j2 <<< 27) |||
        (imm11 <<< 16)) &&& 0x2fff07ff) := by
  rfl

private theorem ofNat_shift (x n : Nat) :
    BitVec.ofNat 25 (x <<< n) = BitVec.ofNat 25 x <<< n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod_mod]

theorem decode (delta : BitVec 25) (even : delta &&& 1 = 0) :
    decodeWide (first delta) (second delta) = some (.bl delta.toInt) := by
  refine decodeWide_bl _ _ _ ?_ ?_ ?_ ?_
  · unfold first second
    rw [word_eq]
    bv_decide
  · unfold first second
    rw [word_eq]
    bv_decide
  · unfold first second
    rw [word_eq]
    bv_decide
  · simp only [blOffset, BitVec.ofNat_or, ofNat_shift, BitVec.ofNat_toNat]
    have boolBits (b : Bool) : BitVec.ofNat 25 b.toNat = (BitVec.ofBool b).setWidth 25 := by
      cases b <;> rfl
    simp only [boolBits]
    unfold first second
    rw [word_eq]
    bv_decide

theorem wide (delta : BitVec 25) : isWidePrefix (first delta) = true := by
  have high : (first delta).extractLsb' 11 5 = 30 := by
    unfold first
    rw [word_eq]
    bv_decide
  unfold isWidePrefix
  simp only [decide_eq_true_eq]
  have highNat := congrArg BitVec.toNat high
  rw [BitVec.extractLsb'_toNat] at highNat
  have fit := (first delta).isLt
  rw [Nat.shiftRight_eq_div_pow] at highNat
  change (first delta).toNat / 2048 % 32 = 30 at highNat
  change (first delta).toNat < 65536 at fit
  omega

def callResult (s : State) (target : Addr32) : State :=
  (s.setReg Reg4.lr ((s.pc + 4#32) ||| 1)).setPc target

theorem execute {s : State} {target : Addr32} (prof : Profile) (delta : BitVec 25)
    (clear : s.itState = 0)
    (reaches : s.pc + 4 + delta.signExtend 32 = target)
    (alignedTarget : target.getLsbD 0 = false) :
    exec prof (.bl delta.toInt) s = some (callResult s target) := by
  change s.pc + 4 + BitVec.ofInt 32 delta.toInt = target at reaches
  simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, State.inITBlock, State.advanceIT, State.setReg, State.setPc,
    clear, callResult, Reg4.lr, Reg4.pc]
  have pc : s.pc + 4#32 + BitVec.ofInt 32 delta.toInt = target := reaches
  rw [pc]
  exact ⟨alignedTarget, rfl⟩

private theorem callResultEquiv {o : Rel.Obs} {initial l r : State} {target : Addr32}
    (related : o.Eq initial l r) : o.Eq initial (callResult l target) (callResult r target) := by
  obtain ⟨pc, live, clearL, clearR, regs, mem⟩ := related
  refine ⟨rfl, live, clearL, clearR, ?_, mem⟩
  intro reg observed
  by_cases same : reg = Reg4.pc
  · simp [State.reg, same, callResult, State.setPc]
  · by_cases link : reg = Reg4.lr
    · subst reg
      simp [callResult, State.reg, State.setReg, State.setPc, Reg4.lr, Reg4.pc, pc]
    · simpa [callResult, State.reg, State.setReg, State.setPc, same, link,
        show Reg4.lr ≠ Reg4.pc by decide] using regs reg observed

/-- Extract the prefix execution and, when reached, the final BL transfer. -/
theorem splitCallRun {prof : Profile} {body image : NoCompiler.ISA.Armv7EM.Code} {bodyDom imageDom : Dom32}
    {site target : Addr32} {delta : BitVec 25} {s result : State}
    (domain : ∀ st, InD imageDom st ↔ InD bodyDom st ∨ (st.pc = site ∧ st.halted = false))
    (outsideBody : ¬ bodyDom.mem site) (outsideTarget : ¬ imageDom.mem target)
    (same : ∀ pc, bodyDom.mem pc → body.instr pc = image.instr pc)
    (fetch : image.instr site = some (.bl delta.toInt))
    (reaches : site + 4 + delta.signExtend 32 = target) (targetEven : target.getLsbD 0 = false)
    (keepsIT : ∀ t, Rel.Run prof body bodyDom s t → t.itState = 0)
    (run : Rel.Run prof image imageDom s result) :
    ∃ middle, Rel.Run prof body bodyDom s middle ∧
      result = if middle.pc = site ∧ middle.halted = false then callResult middle target else middle := by
  induction run with
  | @done a stopped =>
    have notCall : ¬ (a.pc = site ∧ a.halted = false) :=
      fun hc => stopped ((domain _).mpr (.inr hc))
    exact ⟨a, .done (fun hb => stopped ((domain _).mpr (.inl hb))), by rw [ite_eq_right notCall]⟩
  | @step a b c active step rest ih =>
    rcases (domain a).mp active with inBody | call
    · have pStep : Step prof body .top a b := by
        cases step with
        | exec live iso permitted took =>
          exact .exec live ((same _ inBody.1).trans iso) permitted took
      obtain ⟨middle, ran, effect⟩ := ih (fun t run => keepsIT t (.step inBody pStep run))
      exact ⟨middle, .step inBody pStep ran, effect⟩
    · have bodyEnd : Rel.Run prof body bodyDom a a := .done fun h =>
        outsideBody (call.1 ▸ h.1)
      have clear := keepsIT a bodyEnd
      have fetched : image.instr a.pc = some (.bl delta.toInt) := call.1 ▸ fetch
      have pc : a.pc + 4 + delta.signExtend 32 = target := call.1 ▸ reaches
      have result : b = callResult a target := by
        cases step with
        | exec _ decoded _ acted =>
          rw [fetched] at decoded
          cases Option.some.inj decoded
          rw [execute prof delta clear pc targetEven] at acted
          exact (Option.some.inj acted).symm
      have outside : ¬ InD imageDom b := by
        intro h
        have atTarget := h.1
        rw [result] at atTarget
        exact outsideTarget atTarget
      have final : b = c := by
        cases rest with
        | done => rfl
        | step next => exact (outside next).elim
      exact ⟨a, bodyEnd, by rw [ite_eq_left call]; exact final.symm.trans result⟩

/-- Compose a checked prefix and the terminal BL for any encodable Thumb target. -/
theorem equivThroughCall {prof : Profile} {leftBody rightBody leftImage rightImage : NoCompiler.ISA.Armv7EM.Code}
    {bodyDom imageDom : Dom32} {site target : Addr32} {delta : BitVec 25}
    {o : Rel.Obs} {s l r : State}
    (domain : ∀ st, InD imageDom st ↔ InD bodyDom st ∨ (st.pc = site ∧ st.halted = false))
    (outsideBody : ¬ bodyDom.mem site) (outsideTarget : ¬ imageDom.mem target)
    (sameL : ∀ pc, bodyDom.mem pc → leftBody.instr pc = leftImage.instr pc)
    (sameR : ∀ pc, bodyDom.mem pc → rightBody.instr pc = rightImage.instr pc)
    (fetchL : leftImage.instr site = some (.bl delta.toInt))
    (fetchR : rightImage.instr site = some (.bl delta.toInt))
    (reaches : site + 4 + delta.signExtend 32 = target)
    (targetEven : target.getLsbD 0 = false)
    (clearL : ∀ t, Rel.Run prof leftBody bodyDom s t → t.itState = 0)
    (clearR : ∀ t, Rel.Run prof rightBody bodyDom s t → t.itState = 0)
    (checked : ∀ a b, Rel.Run prof leftBody bodyDom s a →
      Rel.Run prof rightBody bodyDom s b → o.Eq s a b)
    (runL : Rel.Run prof leftImage imageDom s l) (runR : Rel.Run prof rightImage imageDom s r) :
    o.Eq s l r := by
  obtain ⟨a, runA, resultA⟩ :=
    splitCallRun domain outsideBody outsideTarget sameL fetchL reaches targetEven clearL runL
  obtain ⟨b, runB, resultB⟩ :=
    splitCallRun domain outsideBody outsideTarget sameR fetchR reaches targetEven clearR runR
  have related := checked a b runA runB
  have sameCall : (a.pc = site ∧ a.halted = false) ↔ (b.pc = site ∧ b.halted = false) := by
    rw [related.1, related.2.1]
  by_cases takes : a.pc = site ∧ a.halted = false
  · rw [resultA, resultB, ite_eq_left takes, ite_eq_left (sameCall.mp takes)]
    exact callResultEquiv related
  · rw [resultA, resultB, ite_eq_right takes, ite_eq_right (fun hb => takes (sameCall.mpr hb))]
    exact related

end NoCompiler.Deployment.Link.ThumbCall
