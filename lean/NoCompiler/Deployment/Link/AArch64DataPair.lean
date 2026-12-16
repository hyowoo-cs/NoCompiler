import NoCompiler.Deployment.Link.Relocatable
import NoCompiler.ISA.AArch64.Model.Lemmas
import NoCompiler.ISA.AArch64.Rel.Link
import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.ISA.AArch64.Ext.Lemmas
import Std.Tactic.BVDecide

namespace NoCompiler.Deployment.Link.AArch64DataPair

open NoCompiler
open NoCompiler.ISA.AArch64
open Relocatable

def first (dest : BitVec 5) (pages : BitVec 21) : BitVec 32 :=
  patchWord .a64Adrp (0x90000000 ||| dest.setWidth 32) (pages.signExtend 64)

def second (dest : BitVec 5) (low : BitVec 12) : BitVec 32 :=
  patchWord .a64AddLo12 (0x91000000 ||| dest.setWidth 32 ||| (dest.setWidth 32 <<< 5)) (low.setWidth 64)

private theorem firstBits (dest : BitVec 5) (p : BitVec 21) :
    first dest p = 0x90000000#32 ||| dest.setWidth 32 ||| (((p.setWidth 32 &&& 3) <<< 29) |||
      (((p.setWidth 32 >>> 2) &&& 0x7ffff) <<< 5)) := by
  change (((0x90000000#32 ||| dest.setWidth 32) &&& ~~~(0x60ffffe0#32)) |||
    ((((p.signExtend 64).setWidth 32 &&& 3) <<< 29) |||
      ((((p.signExtend 64).setWidth 32 >>> 2) &&& 0x7ffff) <<< 5)) &&& 0x60ffffe0) = _
  bv_decide

private theorem secondBits (dest : BitVec 5) (lo : BitVec 12) :
    second dest lo = 0x91000000#32 ||| dest.setWidth 32 ||| (dest.setWidth 32 <<< 5) ||| (lo.setWidth 32 <<< 10) := by
  change (((0x91000000#32 ||| dest.setWidth 32 ||| (dest.setWidth 32 <<< 5)) &&& ~~~(0x003ffc00#32)) |||
    (((lo.setWidth 64).setWidth 32 <<< 10) &&& 0x003ffc00)) = _
  bv_decide

theorem decodeFirst (dest : BitVec 5) (proper : dest ≠ 31#5) (pages : BitVec 21) :
    Arm64.decode (first dest pages) = some (.adr true (.gpr dest) (pages.signExtend 64 <<< 12)) := by
  let w := first dest pages
  have nop : (w == 0xd503201f#32) = false := by dsimp [w]; rw [firstBits]; bv_decide
  have svc : (w &&& 0xffe0001f#32 == 0xd4000001#32) = false := by dsimp [w]; rw [firstBits]; bv_decide
  have brk : (w &&& 0xffe0001f#32 == 0xd4200000#32) = false := by dsimp [w]; rw [firstBits]; bv_decide
  have hint : (w &&& 0xfffff01f#32 == 0xd503201f#32) = false := by dsimp [w]; rw [firstBits]; bv_decide
  have udf : (w &&& 0xffff0000#32 == 0#32) = false := by dsimp [w]; rw [firstBits]; bv_decide
  have zva : (w &&& 0xffffffe0#32 == 0xd50b7420#32) = false := by dsimp [w]; rw [firstBits]; bv_decide
  have adr : (w &&& 0x1f000000#32 == 0x10000000#32) = true := by dsimp [w]; rw [firstBits]; bv_decide
  have mode : w.getLsbD 31 = true := by dsimp [w]; rw [firstBits]; bv_decide
  have destField : w.extractLsb' 0 5 = dest := by dsimp [w]; rw [firstBits]; bv_decide
  have imm : w.extractLsb' 5 19 ++ w.extractLsb' 29 2 = pages := by dsimp [w]; rw [firstBits]; bv_decide
  change Arm64.decode w = _
  unfold Arm64.decode
  simp only [nop, svc, brk, hint, udf, Bool.false_and, zva, adr, Bool.false_eq_true, ite_false,
    ite_true, mode, destField, imm]
  simp [Arm64.Reg.fromZRBits, proper]

theorem decodeSecond (dest : BitVec 5) (proper : dest ≠ 31#5) (lo : BitVec 12) :
    Arm64.decode (second dest lo) = some (.addSubImm .W64 .ADD (.gpr dest) (.gpr dest) lo false) := by
  let w := second dest lo
  have nop : (w == 0xd503201f#32) = false := by dsimp [w]; rw [secondBits]; bv_decide
  have svc : (w &&& 0xffe0001f#32 == 0xd4000001#32) = false := by dsimp [w]; rw [secondBits]; bv_decide
  have brk : (w &&& 0xffe0001f#32 == 0xd4200000#32) = false := by dsimp [w]; rw [secondBits]; bv_decide
  have hint : (w &&& 0xfffff01f#32 == 0xd503201f#32) = false := by dsimp [w]; rw [secondBits]; bv_decide
  have udf : (w &&& 0xffff0000#32 == 0#32) = false := by dsimp [w]; rw [secondBits]; bv_decide
  have zva : (w &&& 0xffffffe0#32 == 0xd50b7420#32) = false := by dsimp [w]; rw [secondBits]; bv_decide
  have adr : (w &&& 0x1f000000#32 == 0x10000000#32) = false := by dsimp [w]; rw [secondBits]; bv_decide
  have add : (w &&& 0x1f800000#32 == 0x11000000#32) = true := by dsimp [w]; rw [secondBits]; bv_decide
  have sf : w.getLsbD 31 = true := by dsimp [w]; rw [secondBits]; bv_decide
  have op : w.getLsbD 30 = false := by dsimp [w]; rw [secondBits]; bv_decide
  have setFlags : w.getLsbD 29 = false := by dsimp [w]; rw [secondBits]; bv_decide
  have sh : w.getLsbD 22 = false := by dsimp [w]; rw [secondBits]; bv_decide
  have dst : w.extractLsb' 0 5 = dest := by dsimp [w]; rw [secondBits]; bv_decide
  have src : w.extractLsb' 5 5 = dest := by dsimp [w]; rw [secondBits]; bv_decide
  have imm : w.extractLsb' 10 12 = lo := by dsimp [w]; rw [secondBits]; bv_decide
  change Arm64.decode w = _
  unfold Arm64.decode
  simp only [nop, svc, brk, hint, udf, Bool.false_and, zva, adr, add, Bool.false_eq_true,
    ite_false, ite_true, sf, op, setFlags, sh, dst, src, imm]
  simp [Arm64.RegWidth.ofBool, Arm64.Reg.fromSPBits, proper, Arm64.AddSubOp.ofBits, Arm64.AddSubOp.setsFlags]

theorem materialize {s : Arm64.State} {target : Word} (dest : BitVec 5) (proper : dest ≠ 31#5) (pages : BitVec 21)
    (fits : (target >>> 12) - (s.pc >>> 12) = pages.signExtend 64) :
    exec (.addSubImm .W64 .ADD (.gpr dest) (.gpr dest) (target.extractLsb' 0 12) false)
      (exec (.adr true (.gpr dest) (pages.signExtend 64 <<< 12)) s) =
        (s.writeReg64 (.gpr dest) target).setPC (s.pc + 8) := by
  have page : (s.pc &&& 0xfffffffffffff000#64) + (pages.signExtend 64 <<< 12) =
      target &&& 0xfffffffffffff000#64 := by
    generalize s.pc = pc at *
    bv_decide
  simp [exec, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.AddWithCarry64, page,
    Arm64.State.writeReg64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, proper]
  funext r
  by_cases reg : r = dest
  · simp only [reg, ite_true]
    bv_decide
  · simp [reg]

private def result (dest : BitVec 5) (s : Arm64.State) (target : Word) : Arm64.State :=
  (s.writeReg64 (.gpr dest) target).setPC (s.pc + 8)

private theorem resultEquiv {o : Rel.Obs} {initial left right : Arm64.State} {target : Word} {dest : BitVec 5} (proper : dest ≠ 31#5)
    (related : o.Eq initial left right) :
    o.Eq initial (result dest left target) (result dest right target) := by
  obtain ⟨pc, live, regs, mem⟩ := related
  refine ⟨congrArg (· + 8) pc, live, ?_, mem⟩
  intro r observed
  change reg (left.writeReg64 (.gpr dest) target) r = reg (right.writeReg64 (.gpr dest) target) r
  have less : dest.toNat < 31 := by
    have limit := dest.isLt
    by_cases lt : dest.toNat < 31
    · exact lt
    · exfalso
      apply proper
      apply BitVec.eq_of_toNat_eq
      change dest.toNat = 31
      omega
  let regId : Reg := ⟨dest.toNat, dest.isLt⟩
  have gpr : Typed.gpr? (.gpr dest) = some regId := by simp [Typed.gpr?, regId, less]
  rw [reg_writeReg64 gpr, reg_writeReg64 gpr]
  by_cases same : r = regId
  · simp [same]
  · simpa only [ite_eq_right same] using regs r observed

private theorem splitDataRun {body image : Code} {bodyDom imageDom : Dom} {site target : Word}
    {pages : BitVec 21} {s finish : Arm64.State} {dest : BitVec 5}
    (proper : dest ≠ 31#5)
    (domain : ∀ st, InD imageDom st ↔ InD bodyDom st ∨
      ((st.pc = site ∨ st.pc = site + 4) ∧ st.status = .Running))
    (outsideBody : ¬ bodyDom.mem site) (outsideResult : ¬ imageDom.mem (site + 8))
    (same : ∀ pc, bodyDom.mem pc → body.fetch pc = image.fetch pc)
    (noMiddle : ∀ a b, bodyDom.mem a.pc → Step body Perm.top a b → b.pc ≠ site + 4)
    (fetchL : image.fetch site = some (first dest pages))
    (fetchR : image.fetch (site + 4) = some (second dest (target.extractLsb' 0 12)))
    (fits : (target >>> 12) - (site >>> 12) = pages.signExtend 64)
    (entry : s.pc ≠ site + 4)
    (run : Rel.Run image imageDom s finish) :
    ∃ middle, Rel.Run body bodyDom s middle ∧
      finish = if middle.pc = site ∧ middle.status = .Running then result dest middle target else middle := by
  induction run with
  | @done a stopped =>
    have notPair : ¬ (a.pc = site ∧ a.status = .Running) := fun h =>
      stopped ((domain _).mpr (.inr ⟨.inl h.1, h.2⟩))
    exact ⟨_, .done (fun h => stopped ((domain _).mpr (.inl h))), by rw [ite_eq_right notPair]⟩
  | @step a b c active step rest ih =>
    rcases (domain a).mp active with inBody | pair
    · have pStep := (Rel.step_iff_of_same_fetch (same _ inBody.1)).mpr step
      obtain ⟨middle, ran, out⟩ := ih (noMiddle a b inBody.1 pStep)
      exact ⟨middle, .step inBody pStep ran, out⟩
    · have atSite := pair.1.resolve_right entry
      have fetch0 : image.fetch a.pc = _ := atSite ▸ fetchL
      have decoded0 : instrAt image a.pc = some (.adr true (.gpr dest) (pages.signExtend 64 <<< 12)) := by
        simp only [instrAt, fetch0, Option.bind_some, decodeFirst dest proper]
      obtain ⟨eqMid, _, liveMid⟩ := Step.upstream (P0 := Perm.top) decoded0 True.intro step
      have pcMid : b.pc = site + 4 := by rw [eqMid]; exact congrArg (· + 4) atSite
      have activeMid := (domain b).mpr (.inr ⟨.inr pcMid, by rwa [eqMid]⟩)
      have final : c = result dest a target := by
        cases rest with
        | done stop => exact (stop activeMid).elim
        | @step _ after _ _ move tail =>
          have decoded1 : instrAt image b.pc =
              some (.addSubImm .W64 .ADD (.gpr dest) (.gpr dest) (target.extractLsb' 0 12) false) := by
            simp only [instrAt, pcMid, fetchR, Option.bind_some, decodeSecond dest proper]
          obtain ⟨eqEnd, _, _⟩ := Step.upstream (P0 := Perm.top) decoded1 True.intro move
          rw [eqMid, materialize dest proper pages (atSite ▸ fits)] at eqEnd
          cases tail with
          | done => exact eqEnd
          | step liveAfter =>
            have endPc : after.pc = site + 8 := by rw [eqEnd]; exact congrArg (· + 8) atSite
            exact (outsideResult (endPc ▸ liveAfter.1)).elim
      exact ⟨a, .done (fun h => outsideBody (atSite ▸ h.1)),
        by rw [ite_eq_left ⟨atSite, pair.2⟩]; exact final⟩

/-- Materializing an arbitrary linkable symbol address after equivalent prefixes
    preserves the observations of the two results. -/
theorem equivThroughData {leftBody rightBody leftImage rightImage : Code}
    {bodyDom imageDom : Dom} {site target : Word} {pages : BitVec 21} {dest : BitVec 5}
    {o : Rel.Obs} {s l r : Arm64.State}
    (proper : dest ≠ 31#5)
    (domain : ∀ st, InD imageDom st ↔ InD bodyDom st ∨
      ((st.pc = site ∨ st.pc = site + 4) ∧ st.status = .Running))
    (outsideBody : ¬ bodyDom.mem site) (outsideResult : ¬ imageDom.mem (site + 8))
    (sameL : ∀ pc, bodyDom.mem pc → leftBody.fetch pc = leftImage.fetch pc)
    (sameR : ∀ pc, bodyDom.mem pc → rightBody.fetch pc = rightImage.fetch pc)
    (noMiddleL : ∀ a b, bodyDom.mem a.pc → Step leftBody Perm.top a b → b.pc ≠ site + 4)
    (noMiddleR : ∀ a b, bodyDom.mem a.pc → Step rightBody Perm.top a b → b.pc ≠ site + 4)
    (firstL : leftImage.fetch site = some (first dest pages))
    (secondL : leftImage.fetch (site + 4) = some (second dest (target.extractLsb' 0 12)))
    (firstR : rightImage.fetch site = some (first dest pages))
    (secondR : rightImage.fetch (site + 4) = some (second dest (target.extractLsb' 0 12)))
    (fits : (target >>> 12) - (site >>> 12) = pages.signExtend 64) (start : s.pc ≠ site + 4)
    (checked : ∀ a b, Rel.Run leftBody bodyDom s a → Rel.Run rightBody bodyDom s b → o.Eq s a b)
    (runL : Rel.Run leftImage imageDom s l) (runR : Rel.Run rightImage imageDom s r) :
    o.Eq s l r := by
  obtain ⟨a, runA, outA⟩ :=
    splitDataRun proper domain outsideBody outsideResult sameL noMiddleL firstL secondL fits start runL
  obtain ⟨b, runB, outB⟩ :=
    splitDataRun proper domain outsideBody outsideResult sameR noMiddleR firstR secondR fits start runR
  have related := checked a b runA runB
  have samePair : (a.pc = site ∧ a.status = .Running) ↔ (b.pc = site ∧ b.status = .Running) := by
    rw [related.1, related.2.1]
  by_cases reached : a.pc = site ∧ a.status = .Running
  · rw [outA, outB, ite_eq_left reached, ite_eq_left (samePair.mp reached)]
    exact resultEquiv proper related
  · rw [outA, outB, ite_eq_right reached, ite_eq_right (fun hb => reached (samePair.mpr hb))]
    exact related

end NoCompiler.Deployment.Link.AArch64DataPair
