import NoCompiler.Deployment.Link.RV64CallPair

namespace NoCompiler.Deployment.Link.RV64DataPair

open NoCompiler NoCompiler.ISA.RV64
open RV64Object (fixAuipc fixJalr hi20 lo12 hi_lo)

def first (rd : BitVec 5) (delta : BitVec 32) : BitVec 32 :=
  fixAuipc (0x17 ||| (rd.setWidth 32 <<< 7)) delta

def second (rd : BitVec 5) (delta : BitVec 32) : BitVec 32 :=
  fixJalr (0x13 ||| (rd.setWidth 32 <<< 7) ||| (rd.setWidth 32 <<< 15)) delta

def reg (rd : BitVec 5) : Reg := ⟨rd.toNat, rd.isLt⟩

private theorem bits_extract (w : BitVec 32) (lo width : Nat) :
    bits w lo width = (w.extractLsb' lo width).toNat := by
  simp [bits, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem decodeFirst (rd : BitVec 5) (delta : BitVec 32) :
    decode (first rd delta) = some (.auipc (reg rd) (hi20 delta)) := by
  let w := first rd delta
  have op : w.extractLsb' 0 7 = 0x17#7 := by dsimp [w, first, fixAuipc, hi20]; bv_decide
  have rdField : w.extractLsb' 7 5 = rd := by dsimp [w, first, fixAuipc, hi20]; bv_decide
  have imm : w.extractLsb' 12 20 = hi20 delta := by dsimp [w, first, fixAuipc, hi20]; bv_decide
  have dest : regAt w 7 = reg rd := by
    apply Fin.ext
    change bits w 7 5 = rd.toNat
    rw [bits_extract, rdField]
  change decode w = _
  simp only [decode, bits_extract w 0 7, op, dest, immU, bits_extract w 12 20, imm,
    BitVec.ofNat_toNat]
  rfl

theorem decodeSecond (rd : BitVec 5) (delta : BitVec 32) :
    decode (second rd delta) = some (.iop .addi (reg rd) (reg rd) (lo12 delta)) := by
  let w := second rd delta
  have op : w.extractLsb' 0 7 = 0x13#7 := by dsimp [w, second, fixJalr, lo12]; bv_decide
  have rdField : w.extractLsb' 7 5 = rd := by dsimp [w, second, fixJalr, lo12]; bv_decide
  have rsField : w.extractLsb' 15 5 = rd := by dsimp [w, second, fixJalr, lo12]; bv_decide
  have fnField : w.extractLsb' 12 3 = 0#3 := by dsimp [w, second, fixJalr, lo12]; bv_decide
  have imm : w.extractLsb' 20 12 = lo12 delta := by dsimp [w, second, fixJalr, lo12]; bv_decide
  have dest : regAt w 7 = reg rd := by
    apply Fin.ext
    change bits w 7 5 = rd.toNat
    rw [bits_extract, rdField]
  have src : regAt w 15 = reg rd := by
    apply Fin.ext
    change bits w 15 5 = rd.toNat
    rw [bits_extract, rsField]
  change decode w = _
  simp only [decode, bits_extract w 0 7, bits_extract w 12 3, op, fnField, dest, src,
    immI, bits_extract w 20 12, imm, BitVec.ofNat_toNat]
  rfl

/-- AUIPC and ADDI materialize the linker's chosen address in their shared destination. -/
theorem materialize (s : State) (rd : BitVec 5) (nonzero : reg rd ≠ 0)
    (delta : BitVec 32) (range : delta.slt 0x7ffff800#32)
    (target : Word) (resolved : s.pc + delta.signExtend 64 = target) :
    let mid := (s.setReg (reg rd) (s.pc + ((hi20 delta).setWidth 32 <<< 12).signExtend 64)).setPc (s.pc + 4)
    exec (.auipc (reg rd) (hi20 delta)) s = some mid ∧
    exec (.iop .addi (reg rd) (reg rd) (lo12 delta)) mid =
      some ((s.setReg (reg rd) target).setPc (s.pc + 8)) := by
  refine ⟨by simp [exec], ?_⟩
  simp [exec, evalI, State.setPc, State.setReg, State.reg, State.upd, nonzero,
    BitVec.add_assoc, hi_lo delta range, resolved]
  funext r
  by_cases same : r = reg rd <;> simp [State.upd, same]

def result (s : State) (rd : BitVec 5) (target : Word) : State :=
  (s.setReg (reg rd) target).setPc (s.pc + 8)

private theorem resultEquiv {o : Rel.Obs} {initial l r : State} {rd : BitVec 5} {target : Word}
    (nonzero : reg rd ≠ 0) (h : o.Eq initial l r) : o.Eq initial (result l rd target) (result r rd target) := by
  obtain ⟨pc, status, trace, registers, memory⟩ := h
  refine ⟨congrArg (· + 8) pc, ?_, ?_, ?_, ?_⟩
  · simpa [result, State.setReg, State.setPc, nonzero] using status
  · simpa [result, State.setReg, State.setPc, nonzero] using trace
  · intro rr observed
    change (l.setReg (reg rd) target).reg rr = (r.setReg (reg rd) target).reg rr
    by_cases same : rr = reg rd
    · subst rr
      simp [State.setReg, State.reg, State.upd, nonzero]
    · by_cases zero : rr = 0
      · simp [State.reg, zero]
      · simpa [State.setReg, State.reg, State.upd, nonzero, same, zero] using registers rr observed
  · simpa [result, State.setReg, State.setPc, nonzero] using memory

theorem splitDataRun {body image : Code} {bodyDom imageDom : Dom} {site target : Word}
    {rd : BitVec 5} {delta : BitVec 32} {s out : State}
    (nonzero : reg rd ≠ 0)
    (domain : ∀ st, Rel.inRun imageDom st ↔ Rel.inRun bodyDom st ∨
      ((st.pc = site ∨ st.pc = site + 4) ∧ st.exit = none))
    (outsideBody : ¬ bodyDom.mem site) (outsideResult : ¬ imageDom.mem (site + 8))
    (same : ∀ pc, bodyDom.mem pc → body.fetch pc = image.fetch pc)
    (noMiddle : ∀ a b, bodyDom.mem a.pc → Step body .top a b → b.pc ≠ site + 4)
    (firstFetch : image.fetch site = some (first rd delta))
    (secondFetch : image.fetch (site + 4) = some (second rd delta))
    (range : delta.slt 0x7ffff800#32) (reaches : site + delta.signExtend 64 = target)
    (start : s.pc ≠ site + 4) (run : Rel.Run image imageDom s out) :
    ∃ mid, Rel.Run body bodyDom s mid ∧
      out = if mid.pc = site ∧ mid.exit = none then result mid rd target else mid := by
  have decFirst : image.instr site = some (.auipc (reg rd) (hi20 delta)) := by
    unfold Code.instr
    rw [firstFetch]
    exact decodeFirst rd delta
  have decSecond : image.instr (site + 4) = some (.iop .addi (reg rd) (reg rd) (lo12 delta)) := by
    unfold Code.instr
    rw [secondFetch]
    exact decodeSecond rd delta
  apply RV64CallPair.splitTerminalRun domain outsideBody _ same noMiddle decFirst decSecond
    (by intro h; cases h) (by intro h; cases h) _ start run
  · intro a atSite
    change ¬ imageDom.mem (a.pc + 8)
    rwa [atSite]
  · intro a atSite live
    let mid := (a.setReg (reg rd) (a.pc + ((hi20 delta).setWidth 32 <<< 12).signExtend 64)).setPc (a.pc + 4)
    have pc : mid.pc = a.pc + 4 := rfl
    obtain ⟨exeFirst, exeSecond⟩ := materialize a rd nonzero delta range target (atSite ▸ reaches)
    have decMid : image.instr mid.pc = some (.iop .addi (reg rd) (reg rd) (lo12 delta)) := by rw [pc, atSite]; exact decSecond
    have decAt : image.instr a.pc = some (.auipc (reg rd) (hi20 delta)) := atSite ▸ decFirst
    have liveMid : mid.exit = none := by simpa [mid, State.setReg, State.setPc, nonzero] using live
    exact ⟨mid, pc, .exec live decAt trivial exeFirst, .exec liveMid decMid trivial exeSecond⟩

theorem equivThroughData {leftBody rightBody leftImage rightImage : Code}
    {bodyDom imageDom : Dom} {site target : Word} {dest : BitVec 5} {delta : BitVec 32}
    {o : Rel.Obs} {s left right : State} (nonzero : reg dest ≠ 0)
    (domain : ∀ st, Rel.inRun imageDom st ↔ Rel.inRun bodyDom st ∨
      ((st.pc = site ∨ st.pc = site + 4) ∧ st.exit = none))
    (outsideBody : ¬ bodyDom.mem site) (outsideResult : ¬ imageDom.mem (site + 8))
    (leftSame : ∀ pc, bodyDom.mem pc → leftBody.fetch pc = leftImage.fetch pc)
    (rightSame : ∀ pc, bodyDom.mem pc → rightBody.fetch pc = rightImage.fetch pc)
    (noMiddleL : ∀ a b, bodyDom.mem a.pc → Step leftBody .top a b → b.pc ≠ site + 4)
    (noMiddleR : ∀ a b, bodyDom.mem a.pc → Step rightBody .top a b → b.pc ≠ site + 4)
    (firstL : leftImage.fetch site = some (first dest delta))
    (secondL : leftImage.fetch (site + 4) = some (second dest delta))
    (firstR : rightImage.fetch site = some (first dest delta))
    (secondR : rightImage.fetch (site + 4) = some (second dest delta))
    (range : delta.slt 0x7ffff800#32) (reaches : site + delta.signExtend 64 = target)
    (start : s.pc ≠ site + 4)
    (checked : ∀ l r, Rel.Run leftBody bodyDom s l → Rel.Run rightBody bodyDom s r → o.Eq s l r)
    (runL : Rel.Run leftImage imageDom s left) (runR : Rel.Run rightImage imageDom s right) :
    o.Eq s left right := by
  obtain ⟨l, lRun, lResult⟩ :=
    splitDataRun nonzero domain outsideBody outsideResult leftSame noMiddleL firstL secondL range reaches start runL
  obtain ⟨r, rRun, rResult⟩ :=
    splitDataRun nonzero domain outsideBody outsideResult rightSame noMiddleR firstR secondR range reaches start runR
  have equiv := checked l r lRun rRun
  have same : (l.pc = site ∧ l.exit = none) ↔ (r.pc = site ∧ r.exit = none) := by
    rw [equiv.1, equiv.2.1]
  by_cases linked : l.pc = site ∧ l.exit = none
  · rw [lResult, rResult, ite_eq_left linked, ite_eq_left (same.mp linked)]
    exact resultEquiv nonzero equiv
  · rw [lResult, rResult, ite_eq_right linked, ite_eq_right (fun h => linked (same.mpr h))]
    exact equiv

end NoCompiler.Deployment.Link.RV64DataPair
