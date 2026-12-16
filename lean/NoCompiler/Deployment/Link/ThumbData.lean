import NoCompiler.Deployment.Link.Relocatable
import NoCompiler.ISA.Armv7EM.Rel.Spec
import Std.Tactic.BVDecide

namespace NoCompiler.Deployment.Link.ThumbData
open NoCompiler.ISA.Armv7EM

open NoCompiler.Deployment.Link.Relocatable (patchWord)

def reg (rd : BitVec 4) : Reg4 := ⟨rd.toNat, rd.isLt⟩

def lowWord (rd : BitVec 4) (target : Addr32) : BitVec 32 :=
  patchWord .thumbMovw (0x0000f240 ||| (rd.setWidth 32 <<< 24)) (target.setWidth 64)

def highWord (rd : BitVec 4) (target : Addr32) : BitVec 32 :=
  patchWord .thumbMovt (0x0000f2c0 ||| (rd.setWidth 32 <<< 24)) (target.setWidth 64)

def halfwords (rd : BitVec 4) (target : Addr32) : Array Halfword :=
  let low := lowWord rd target
  let high := highWord rd target
  #[low.extractLsb' 0 16, low.extractLsb' 16 16, high.extractLsb' 0 16, high.extractLsb' 16 16]

def first (w : BitVec 32) : Halfword := w.extractLsb' 0 16
def second (w : BitVec 32) : Halfword := w.extractLsb' 16 16

private def encoded (opcode : BitVec 32) (rd : BitVec 4) (imm : BitVec 32) : BitVec 32 :=
  (opcode ||| (rd.setWidth 32 <<< 24)) &&& 0x8f00fbf0 |||
    ((((imm >>> 12) &&& 0xf) ||| (((imm >>> 11) &&& 1) <<< 10) |||
      (((imm >>> 8) &&& 7) <<< 28) ||| ((imm &&& 0xff) <<< 16)) &&& 0x70ff040f)

private theorem lowEq (rd : BitVec 4) (target : Addr32) :
    lowWord rd target = encoded 0xf240 rd target :=
  Relocatable.patchThumbMove _ target false

private theorem highEq (rd : BitVec 4) (target : Addr32) :
    highWord rd target = encoded 0xf2c0 rd (target >>> 16) :=
  Relocatable.patchThumbMove _ target true

theorem decodeLow (rd : BitVec 4) (target : Addr32) (sp : reg rd ≠ Reg4.sp) (pc : reg rd ≠ Reg4.pc) :
    decodeWide (first (lowWord rd target)) (second (lowWord rd target)) =
      some (.movImm (reg rd) ((target.extractLsb' 0 16).setWidth 32) false false none 4) := by
  have valid : (reg rd).val ≠ 13 ∧ (reg rd).val ≠ 15 :=
    ⟨fun h => sp (Fin.ext h), fun h => pc (Fin.ext h)⟩
  refine decodeWide_move _ _ (reg rd) (target.extractLsb' 0 16) false ?_ ?_ ?_ ?_ ?_ valid ?_
  · unfold first second; rw [lowEq]; unfold encoded; bv_decide
  · unfold first second; rw [lowEq]; unfold encoded; bv_decide
  · unfold first second; rw [lowEq]; unfold encoded; bv_decide
  · unfold first second; rw [lowEq]; unfold encoded; bv_decide
  · change (((first (lowWord rd target) ++ second (lowWord rd target)).extractLsb' 8 4).toNat) = rd.toNat
    apply congrArg BitVec.toNat
    unfold first second; rw [lowEq]; unfold encoded; bv_decide
  · unfold first second moveWideImmediate; rw [lowEq]; unfold encoded; bv_decide

theorem decodeHigh (rd : BitVec 4) (target : Addr32) (sp : reg rd ≠ Reg4.sp) (pc : reg rd ≠ Reg4.pc) :
    decodeWide (first (highWord rd target)) (second (highWord rd target)) =
      some (.movt (reg rd) (target.extractLsb' 16 16)) := by
  have valid : (reg rd).val ≠ 13 ∧ (reg rd).val ≠ 15 :=
    ⟨fun h => sp (Fin.ext h), fun h => pc (Fin.ext h)⟩
  refine decodeWide_move _ _ (reg rd) (target.extractLsb' 16 16) true ?_ ?_ ?_ ?_ ?_ valid ?_
  · unfold first second; rw [highEq]; unfold encoded; bv_decide
  · unfold first second; rw [highEq]; unfold encoded; bv_decide
  · unfold first second; rw [highEq]; unfold encoded; bv_decide
  · unfold first second; rw [highEq]; unfold encoded; bv_decide
  · change (((first (highWord rd target) ++ second (highWord rd target)).extractLsb' 8 4).toNat) = rd.toNat
    apply congrArg BitVec.toNat
    unfold first second; rw [highEq]; unfold encoded; bv_decide
  · unfold first second moveWideImmediate; rw [highEq]; unfold encoded; bv_decide

private theorem wideOfField (hw : Halfword) (high : hw.extractLsb' 11 5 = 30) :
    isWidePrefix hw = true := by
  unfold isWidePrefix
  simp only [decide_eq_true_eq]
  have h := congrArg BitVec.toNat high
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h
  change hw.toNat / 2048 % 32 = 30 at h
  have fit := hw.isLt
  change hw.toNat < 65536 at fit
  omega

theorem wideLow (rd : BitVec 4) (target : Addr32) :
    isWidePrefix (first (lowWord rd target)) = true := by
  apply wideOfField
  unfold first
  rw [lowEq]
  unfold encoded
  bv_decide

theorem wideHigh (rd : BitVec 4) (target : Addr32) :
    isWidePrefix (first (highWord rd target)) = true := by
  apply wideOfField
  unfold first
  rw [highEq]
  unfold encoded
  bv_decide

def result (s : State) (rd : Reg4) (target : Word32) : State :=
  (s.setReg rd target).setPc (s.pc + 8)

theorem materialize (prof : Profile) (s : State) (rd : Reg4) (target : Word32)
    (clear : s.itState = 0) (noSp : rd ≠ Reg4.sp) (noPc : rd ≠ Reg4.pc) :
    let low := (target.extractLsb' 0 16).setWidth 32
    let mid := (s.setReg rd low).setPc (s.pc + 4)
    exec prof (.movImm rd low false false none 4) s = some mid ∧
      exec prof (.movt rd (target.extractLsb' 16 16)) mid = some (result s rd target) := by
  have topLow : target.extractLsb' 16 16 ++ target.extractLsb' 0 16 = target := by bv_decide
  have lower : ((target.extractLsb' 0 16).setWidth 32).extractLsb' 0 16 =
      target.extractLsb' 0 16 := by bv_decide
  refine ⟨?_, ?_⟩
  · simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, Instr.width, spWriteGuard,
      State.inITBlock, State.advanceIT, State.setPc, State.setReg, clear, noSp, noPc]
  · simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, Instr.width, spWriteGuard,
      State.inITBlock, State.advanceIT, State.setPc, State.setReg, State.reg, clear, noSp, noPc,
      result, lower, topLow, BitVec.add_assoc]
    funext r
    by_cases h : r = rd <;> simp [h]

/-- Extract the certified prefix and the final two MOV instructions when reached. -/
theorem splitRun {prof : Profile} {body image : NoCompiler.ISA.Armv7EM.Code} {bodyDom imageDom : Dom32}
    {site : Addr32} {dest : Reg4} {target : Word32} {s out : State}
    (noSp : dest ≠ Reg4.sp) (noPc : dest ≠ Reg4.pc)
    (domain : ∀ t, InD imageDom t ↔ InD bodyDom t ∨
      ((t.pc = site ∨ t.pc = site + 4) ∧ t.halted = false))
    (outsideBody : ¬ bodyDom.mem site) (outsideResult : ¬ imageDom.mem (site + 8))
    (same : ∀ pc, bodyDom.mem pc → body.instr pc = image.instr pc)
    (noMiddle : ∀ a b, bodyDom.mem a.pc → a.itState = 0 → Step prof body .top a b →
      b.itState = 0 ∧ b.pc ≠ site + 4)
    (first : image.instr site =
      some (.movImm dest ((target.extractLsb' 0 16).setWidth 32) false false none 4))
    (second : image.instr (site + 4) = some (.movt dest (target.extractLsb' 16 16)))
    (clear : s.itState = 0)
    (start : s.pc ≠ site + 4) (run : Rel.Run prof image imageDom s out) :
    ∃ mid, Rel.Run prof body bodyDom s mid ∧
      out = if mid.pc = site ∧ mid.halted = false then result mid dest target else mid := by
  induction run with
  | @done a stopped =>
    have skip : ¬ (a.pc = site ∧ a.halted = false) :=
      fun h => stopped ((domain _).mpr (.inr ⟨.inl h.1, h.2⟩))
    exact ⟨a, .done (fun hb => stopped ((domain _).mpr (.inl hb))), by rw [ite_eq_right skip]⟩
  | @step a b c active step rest ih =>
    rcases (domain a).mp active with inBody | inPair
    · have bodyStep : Step prof body .top a b := by
        cases step with
        | exec live decoded allowed acted =>
          exact .exec live ((same _ inBody.1).trans decoded) allowed acted
      obtain ⟨nextClear, nextPc⟩ := noMiddle a b inBody.1 clear bodyStep
      obtain ⟨m, ran, eq⟩ := ih nextClear nextPc
      exact ⟨m, .step inBody bodyStep ran, eq⟩
    · have atSite := inPair.1.resolve_right start
      have done : Rel.Run prof body bodyDom a a := .done fun h => outsideBody (atSite ▸ h.1)
      let mid := (a.setReg dest ((target.extractLsb' 0 16).setWidth 32)).setPc (a.pc + 4)
      obtain ⟨takesFirst, takesSecond⟩ := materialize prof a dest target clear noSp noPc
      have firstAt : image.instr a.pc =
          some (.movImm dest ((target.extractLsb' 0 16).setWidth 32) false false none 4) := atSite ▸ first
      have isMid : b = mid := by
        cases step with
        | exec _ decoded _ acted =>
          rw [firstAt] at decoded
          cases Option.some.inj decoded
          rw [takesFirst] at acted
          exact (Option.some.inj acted).symm

      have midPc : b.pc = site + 4 := by rw [isMid]; exact congrArg (· + 4) atSite
      have midLive : b.halted = false := by
        rw [isMid]
        simpa [mid, State.setPc, State.setReg, noPc] using inPair.2
      have final : c = result a dest target := by
        cases rest with
        | done stopped => exact (stopped ((domain _).mpr (.inr ⟨.inr midPc, midLive⟩))).elim
        | @step _ after _ _ stepNext tail =>
          have secondAt : image.instr b.pc = some (.movt dest (target.extractLsb' 16 16)) := midPc ▸ second
          have isAfter : after = result a dest target := by
            cases stepNext with
            | exec _ decoded _ acted =>
              rw [secondAt] at decoded
              cases Option.some.inj decoded
              rw [isMid, takesSecond] at acted
              exact (Option.some.inj acted).symm
          cases tail with
          | done => exact isAfter
          | step inside =>
            rw [isAfter] at inside
            exact (outsideResult (atSite ▸ inside.1)).elim
      exact ⟨a, done, by rw [ite_eq_left ⟨atSite, inPair.2⟩]; exact final⟩


private theorem resultEquiv {o : Rel.Obs} {initial l r : State} {dest : Reg4} {target : Word32}
    (noPc : dest ≠ Reg4.pc) (related : o.Eq initial l r) :
    o.Eq initial (result l dest target) (result r dest target) := by
  obtain ⟨pc, live, clearL, clearR, regs, mem⟩ := related
  refine ⟨congrArg (· + 8) pc, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [result, State.setReg, State.setPc, noPc] using live
  · simpa [result, State.setReg, State.setPc, noPc] using clearL
  · simpa [result, State.setReg, State.setPc, noPc] using clearR
  · intro reg observed
    by_cases atPC : reg = Reg4.pc
    · simp [result, State.reg, State.setPc, atPC, pc]
    · by_cases written : reg = dest
      · simp [result, State.reg, State.setReg, State.setPc, noPc, written]
      · simpa [result, State.reg, State.setReg, State.setPc, noPc, atPC, written] using regs reg observed
  · simpa [result, State.setReg, State.setPc, noPc] using mem

theorem equivThroughData {prof : Profile} {leftBody rightBody leftImage rightImage : NoCompiler.ISA.Armv7EM.Code}
    {bodyDom imageDom : Dom32} {site : Addr32} {dest : Reg4} {target : Word32}
    {o : Rel.Obs} {s l r : State} (noSp : dest ≠ Reg4.sp) (noPc : dest ≠ Reg4.pc)
    (domain : ∀ t, InD imageDom t ↔ InD bodyDom t ∨
      ((t.pc = site ∨ t.pc = site + 4) ∧ t.halted = false))
    (outsideBody : ¬ bodyDom.mem site) (outsideResult : ¬ imageDom.mem (site + 8))
    (sameL : ∀ pc, bodyDom.mem pc → leftBody.instr pc = leftImage.instr pc)
    (sameR : ∀ pc, bodyDom.mem pc → rightBody.instr pc = rightImage.instr pc)
    (noMiddleL : ∀ a b, bodyDom.mem a.pc → a.itState = 0 → Step prof leftBody .top a b →
      b.itState = 0 ∧ b.pc ≠ site + 4)
    (noMiddleR : ∀ a b, bodyDom.mem a.pc → a.itState = 0 → Step prof rightBody .top a b →
      b.itState = 0 ∧ b.pc ≠ site + 4)
    (firstL : leftImage.instr site =
      some (.movImm dest ((target.extractLsb' 0 16).setWidth 32) false false none 4))
    (firstR : rightImage.instr site =
      some (.movImm dest ((target.extractLsb' 0 16).setWidth 32) false false none 4))
    (secondL : leftImage.instr (site + 4) = some (.movt dest (target.extractLsb' 16 16)))
    (secondR : rightImage.instr (site + 4) = some (.movt dest (target.extractLsb' 16 16)))
    (clear : s.itState = 0)
    (start : s.pc ≠ site + 4)
    (checked : ∀ a b, Rel.Run prof leftBody bodyDom s a →
      Rel.Run prof rightBody bodyDom s b → o.Eq s a b)
    (runL : Rel.Run prof leftImage imageDom s l) (runR : Rel.Run prof rightImage imageDom s r) :
    o.Eq s l r := by
  obtain ⟨a, ranL, outL⟩ := splitRun noSp noPc domain outsideBody outsideResult sameL noMiddleL
    firstL secondL clear start runL
  obtain ⟨b, ranR, outR⟩ := splitRun noSp noPc domain outsideBody outsideResult sameR noMiddleR
    firstR secondR clear start runR
  have h := checked a b ranL ranR
  have same : (a.pc = site ∧ a.halted = false) ↔ (b.pc = site ∧ b.halted = false) := by
    rw [h.1, h.2.1]
  by_cases atPair : a.pc = site ∧ a.halted = false
  · rw [outL, outR, ite_eq_left atPair, ite_eq_left (same.mp atPair)]
    exact resultEquiv noPc h
  · rw [outL, outR, ite_eq_right atPair, ite_eq_right (fun h => atPair (same.mpr h))]
    exact h

end NoCompiler.Deployment.Link.ThumbData
