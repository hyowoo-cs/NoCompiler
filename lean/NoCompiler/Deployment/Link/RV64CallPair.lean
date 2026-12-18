import NoCompiler.Deployment.Link.RV64Object
import NoCompiler.ISA.RV64.Rel.Equiv
import NoCompiler.ISA.RV64.Rel.Composition.CallProof

namespace NoCompiler.Deployment.Link.RV64CallPair
open NoCompiler NoCompiler.ISA.RV64
open RV64Object

private theorem bits_extract (w : BitVec 32) (lo width : Nat) :
    bits w lo width = (w.extractLsb' lo width).toNat := by
  simp [bits, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem decodeAuipc (d : BitVec 32) :
    decode (fixAuipc 0x97 d) = some (.auipc Reg.ra (hi20 d)) := by
  let word := fixAuipc 0x97 d
  have op : word.extractLsb' 0 7 = 0x17#7 := by dsimp [word, fixAuipc, hi20]; bv_decide
  have dest : word.extractLsb' 7 5 = 1#5 := by dsimp [word, fixAuipc, hi20]; bv_decide
  have imm : word.extractLsb' 12 20 = hi20 d := by dsimp [word, fixAuipc, hi20]; bv_decide
  have reg : regAt word 7 = Reg.ra := by
    apply Fin.ext
    change bits word 7 5 = 1
    rw [bits_extract, dest]
    rfl
  suffices decode word = some (.auipc Reg.ra (hi20 d)) from this
  simp only [decode, bits_extract word 0 7, op, reg, immU, bits_extract word 12 20, imm,
    BitVec.ofNat_toNat]
  rfl

theorem decodeJalr (d : BitVec 32) :
    decode (fixJalr 0x000080e7 d) = some (.jalr Reg.ra Reg.ra (lo12 d)) := by
  let word := fixJalr 0x000080e7 d
  have op : word.extractLsb' 0 7 = 0x67#7 := by dsimp [word, fixJalr, lo12]; bv_decide
  have dest : word.extractLsb' 7 5 = 1#5 := by dsimp [word, fixJalr, lo12]; bv_decide
  have func : word.extractLsb' 12 3 = 0#3 := by dsimp [word, fixJalr, lo12]; bv_decide
  have src : word.extractLsb' 15 5 = 1#5 := by dsimp [word, fixJalr, lo12]; bv_decide
  have imm : word.extractLsb' 20 12 = lo12 d := by dsimp [word, fixJalr, lo12]; bv_decide
  have rd : regAt word 7 = Reg.ra := by
    apply Fin.ext
    change bits word 7 5 = 1
    rw [bits_extract, dest]
    rfl
  have rs : regAt word 15 = Reg.ra := by
    apply Fin.ext
    change bits word 15 5 = 1
    rw [bits_extract, src]
    rfl
  suffices decode word = some (.jalr Reg.ra Reg.ra (lo12 d)) from this
  simp only [decode, bits_extract word 0 7, op, rd, rs, bits_extract word 12 3, func,
    immI, bits_extract word 20 12, imm, BitVec.ofNat_toNat]
  rfl

/-- Fetch and execute the two relocated words up to the chosen external entry. -/
private theorem transferWithPc {code : Code} {p : Perm} {s : State} {target : Word}
    (delta : BitVec 32) (range : delta.slt 0x7ffff800#32)
    (reaches : s.pc + delta.signExtend 64 = target)
    (alignedTarget : aligned target 4) (live : s.exit = none)
    (first : code.fetch s.pc = some (fixAuipc 0x97 delta))
    (second : code.fetch (s.pc + 4) = some (fixJalr 0x000080e7 delta)) :
    ∃ mid, mid.pc = s.pc + 4 ∧ Step code p s mid ∧ Step code p mid ((s.setReg Reg.ra (s.pc + 8)).setPc target) := by
  let hi := (s.setReg Reg.ra (s.pc + ((hi20 delta).setWidth 32 <<< 12).signExtend 64)).setPc (s.pc + 4)
  have h₀ : code.instr s.pc = some (.auipc Reg.ra (hi20 delta)) := by
    unfold Code.instr
    rw [first]
    exact decodeAuipc delta
  have h₁ : code.instr hi.pc = some (.jalr Reg.ra Reg.ra (lo12 delta)) := by
    unfold Code.instr
    change (code.fetch (s.pc + 4)).bind decode = _
    rw [second]
    exact decodeJalr delta
  obtain ⟨a, b⟩ := callPair_exec s (rt := Reg.ra) (rd := Reg.ra) (by decide) delta range
  refine ⟨hi, rfl, .exec live h₀ trivial a, .exec live h₁ trivial ?_⟩
  rw [b, reaches]
  have evenTarget : target &&& ~~~1 = target := by
    have low : target.extractLsb' 0 2 = 0 := by
      apply BitVec.eq_of_toNat_eq
      exact alignedTarget
    clear reaches alignedTarget
    bv_decide
  rw [evenTarget, jumpTo, ite_eq_left alignedTarget]
  congr 1
  simp only [State.setPc, State.setReg]
  congr 1
  funext r
  by_cases h : r = Reg.ra
  · simp [State.upd, h, BitVec.add_assoc]
  · simp [State.upd, h]

/-- Fetch and execute the two relocated words up to the chosen external entry. -/
theorem transfer {code : Code} {p : Perm} {s : State} {target : Word}
    (delta : BitVec 32) (range : delta.slt 0x7ffff800#32)
    (reaches : s.pc + delta.signExtend 64 = target)
    (alignedTarget : aligned target 4) (live : s.exit = none)
    (first : code.fetch s.pc = some (fixAuipc 0x97 delta))
    (second : code.fetch (s.pc + 4) = some (fixJalr 0x000080e7 delta)) :
    ∃ mid, Step code p s mid ∧ Step code p mid ((s.setReg Reg.ra (s.pc + 8)).setPc target) := by
  obtain ⟨mid, _, firstStep, secondStep⟩ :=
    transferWithPc delta range reaches alignedTarget live first second
  exact ⟨mid, firstStep, secondStep⟩

private def callResult (s : State) (target : Word) : State :=
  (s.setReg Reg.ra (s.pc + 8)).setPc target

private theorem callResultEquiv {o : Rel.Obs} {initial left right : State} {target : Word}
    (equiv : o.Eq initial left right) : o.Eq initial (callResult left target) (callResult right target) := by
  obtain ⟨pc, status, trace, registers, memory⟩ := equiv
  refine ⟨rfl, status, trace, ?_, memory⟩
  intro rr inObs
  change (left.setReg Reg.ra (left.pc + 8)).reg rr = (right.setReg Reg.ra (right.pc + 8)).reg rr
  have same : left.pc + 8 = right.pc + 8 := congrArg (fun p => p + 8) pc
  rw [same]
  by_cases h : rr = Reg.ra
  · subst rr
    rfl
  · by_cases zero : rr = 0
    · subst rr
      rfl
    · simpa [State.setReg, show Reg.ra ≠ 0 by decide, State.reg, State.upd, h, zero]
        using registers rr inObs

/-- Applying the linked call pair to either side preserves the observations of
    equivalent prefixes and the callee receives the same return address. -/
theorem relatedTransfer {leftCode rightCode : Code} {o : Rel.Obs}
    {initial left right : State} {target : Word}
    (delta : BitVec 32) (range : delta.slt 0x7ffff800#32)
    (reaches : left.pc + delta.signExtend 64 = target)
    (alignedTarget : aligned target 4) (live : left.exit = none)
    (equiv : o.Eq initial left right)
    (firstL : leftCode.fetch left.pc = some (fixAuipc 0x97 delta))
    (secondL : leftCode.fetch (left.pc + 4) = some (fixJalr 0x000080e7 delta))
    (firstR : rightCode.fetch right.pc = some (fixAuipc 0x97 delta))
    (secondR : rightCode.fetch (right.pc + 4) = some (fixJalr 0x000080e7 delta)) :
    ∃ a b l r,
      Step leftCode Perm.top left a ∧ Step leftCode Perm.top a l ∧
      Step rightCode Perm.top right b ∧ Step rightCode Perm.top b r ∧
      l.pc = target ∧ r.pc = target ∧ o.Eq initial l r := by
  obtain ⟨a, _, step0L, step1L⟩ := transferWithPc delta range reaches alignedTarget live firstL secondL
  obtain ⟨b, _, step0R, step1R⟩ :=
    transferWithPc delta range (equiv.1 ▸ reaches) alignedTarget (equiv.2.1 ▸ live) firstR secondR
  exact ⟨a, b, _, _, step0L, step1L, step0R, step1R, rfl, rfl, callResultEquiv equiv⟩

private theorem uniqueInstructionStep {c : Code} {s a b : State} {i : Instr}
    (decoded : c.instr s.pc = some i) (proper : i ≠ .ecall)
    (left : Step c .top s a) (right : Step c .top s b) : a = b := by
  cases left with
  | exec _ dl _ el =>
    rw [decoded] at dl
    cases Option.some.inj dl
    cases right with
    | exec _ dr _ er =>
      rw [decoded] at dr
      cases Option.some.inj dr
      exact Option.some.inj (el.symm.trans er)
    | sys _ dr _ _ => exact (proper (Option.some.inj (decoded.symm.trans dr))).elim
  | sys _ dl _ _ => exact (proper (Option.some.inj (decoded.symm.trans dl))).elim

/-- A complete run exits from the prefix or executes both terminal instructions.
    The second instruction has no independent entry. -/
theorem splitTerminalRun {body image : Code} {bodyDom imageDom : Dom} {site : Word}
    {s result : State} {effect : State → State} {firstInstr secondInstr : Instr}
    (domain : ∀ st, Rel.inRun imageDom st ↔ Rel.inRun bodyDom st ∨
      ((st.pc = site ∨ st.pc = site + 4) ∧ st.exit = none))
    (outsideBody : ¬ bodyDom.mem site)
    (outsideResult : ∀ a, a.pc = site → ¬ imageDom.mem (effect a).pc)
    (same : ∀ pc, bodyDom.mem pc → body.fetch pc = image.fetch pc)
    (noMiddleEdge : ∀ a b, bodyDom.mem a.pc → Step body .top a b → b.pc ≠ site + 4)
    (first : image.instr site = some firstInstr)
    (second : image.instr (site + 4) = some secondInstr)
    (properFirst : firstInstr ≠ .ecall) (properSecond : secondInstr ≠ .ecall)
    (transfer : ∀ a, a.pc = site → a.exit = none → ∃ mid, mid.pc = a.pc + 4 ∧
      Step image .top a mid ∧ Step image .top mid (effect a))
    (start : s.pc ≠ site + 4) (run : Rel.Run image imageDom s result) :
    ∃ middle, Rel.Run body bodyDom s middle ∧
      result = if middle.pc = site ∧ middle.exit = none then effect middle else middle := by
  have core := run.toCore
  clear run
  induction core with
  | @done a h =>
    have notCall : ¬ (a.pc = site ∧ a.exit = none) := fun hc =>
      h ((domain _).mpr (.inr ⟨.inl hc.1, hc.2⟩))
    exact ⟨_, Rel.Run.ofCore (.done fun hb => h ((domain _).mpr (.inl hb))),
      by rw [ite_eq_right notCall]⟩
  | @step a b c inside step rest ih =>
    rcases (domain a).mp inside with bodyIn | call
    · have prefixStep := (Rel.step_iff_of_same_fetch (same _ bodyIn.1)).mpr step
      obtain ⟨mid, ran, result⟩ := ih (noMiddleEdge a b bodyIn.1 prefixStep)
      exact ⟨mid, .step bodyIn.1 prefixStep ran, result⟩
    · have atSite := call.1.resolve_right start
      obtain ⟨mid, midPc, pairFirst, pairSecond⟩ := transfer a atSite call.2
      have decoded : image.instr a.pc = some firstInstr := atSite ▸ first
      have firstSame := uniqueInstructionStep decoded properFirst step pairFirst
      subst b
      obtain ⟨_, _, _, liveMid⟩ := pairSecond.instrOk
      have activeMid : Rel.inRun imageDom mid := (domain _).mpr
        (.inr ⟨.inr (midPc.trans (congrArg (· + 4) atSite)), liveMid⟩)
      have final : c = effect a := by
        cases rest with
        | done stop => exact (stop activeMid).elim
        | @step _ after _ _ move tail =>
          have decoded2 : image.instr mid.pc = some secondInstr := by
            rw [midPc, atSite, second]
          have secondSame := uniqueInstructionStep decoded2 properSecond move pairSecond
          cases tail with
          | done => exact secondSame
          | step liveAfter =>
            exact (outsideResult a atSite (by rw [secondSame] at liveAfter; exact liveAfter.1)).elim
      refine ⟨a, .done (.inl (fun hb => outsideBody (atSite ▸ hb))), ?_⟩
      rw [ite_eq_left ⟨atSite, call.2⟩]
      exact final

/-- A complete run either exits from the prefix or executes both words of the
    terminal call. The second word must have no independent entry. -/
theorem splitCallRun {body image : Code} {bodyDom imageDom : Dom} {site target : Word}
    {delta : BitVec 32} {s result : State}
    (domain : ∀ st, Rel.inRun imageDom st ↔ Rel.inRun bodyDom st ∨
      ((st.pc = site ∨ st.pc = site + 4) ∧ st.exit = none))
    (outsideBody : ¬ bodyDom.mem site) (outsideTarget : ¬ imageDom.mem target)
    (same : ∀ pc, bodyDom.mem pc → body.fetch pc = image.fetch pc)
    (noMiddleEdge : ∀ a b, bodyDom.mem a.pc → Step body .top a b → b.pc ≠ site + 4)
    (first : image.fetch site = some (fixAuipc 0x97 delta))
    (second : image.fetch (site + 4) = some (fixJalr 0x000080e7 delta))
    (range : delta.slt 0x7ffff800#32) (reaches : site + delta.signExtend 64 = target)
    (alignedTarget : aligned target 4) (start : s.pc ≠ site + 4)
    (run : Rel.Run image imageDom s result) :
    ∃ middle, Rel.Run body bodyDom s middle ∧
      result = if middle.pc = site ∧ middle.exit = none then callResult middle target else middle := by
  apply splitTerminalRun domain outsideBody (fun _ _ => outsideTarget) same noMiddleEdge
    (firstInstr := .auipc Reg.ra (hi20 delta)) (secondInstr := .jalr Reg.ra Reg.ra (lo12 delta))
    (by unfold Code.instr; rw [first]; exact decodeAuipc delta)
    (by unfold Code.instr; rw [second]; exact decodeJalr delta)
    (by intro h; cases h) (by intro h; cases h) _ start run
  intro a atSite live
  exact transferWithPc delta range (atSite ▸ reaches) alignedTarget live (atSite ▸ first) (atSite ▸ second)

/-- Lift a checked prefix theorem across a pair whose displacement is resolved at link time. -/
theorem equivThroughCall {leftBody rightBody leftImage rightImage : Code}
    {bodyDom imageDom : Dom} {site target : Word} {delta : BitVec 32}
    {o : Rel.Obs} {s left right : State}
    (domain : ∀ st, Rel.inRun imageDom st ↔ Rel.inRun bodyDom st ∨
      ((st.pc = site ∨ st.pc = site + 4) ∧ st.exit = none))
    (outsideBody : ¬ bodyDom.mem site) (outsideTarget : ¬ imageDom.mem target)
    (leftSame : ∀ pc, bodyDom.mem pc → leftBody.fetch pc = leftImage.fetch pc)
    (rightSame : ∀ pc, bodyDom.mem pc → rightBody.fetch pc = rightImage.fetch pc)
    (noMiddleL : ∀ a b, bodyDom.mem a.pc → Step leftBody .top a b → b.pc ≠ site + 4)
    (noMiddleR : ∀ a b, bodyDom.mem a.pc → Step rightBody .top a b → b.pc ≠ site + 4)
    (firstL : leftImage.fetch site = some (fixAuipc 0x97 delta))
    (secondL : leftImage.fetch (site + 4) = some (fixJalr 0x000080e7 delta))
    (firstR : rightImage.fetch site = some (fixAuipc 0x97 delta))
    (secondR : rightImage.fetch (site + 4) = some (fixJalr 0x000080e7 delta))
    (range : delta.slt 0x7ffff800#32) (reaches : site + delta.signExtend 64 = target)
    (alignedTarget : aligned target 4) (start : s.pc ≠ site + 4)
    (checked : ∀ l r, Rel.Run leftBody bodyDom s l → Rel.Run rightBody bodyDom s r → o.Eq s l r)
    (runL : Rel.Run leftImage imageDom s left) (runR : Rel.Run rightImage imageDom s right) :
    o.Eq s left right := by
  obtain ⟨l, lRun, lResult⟩ :=
    splitCallRun domain outsideBody outsideTarget leftSame noMiddleL firstL secondL range reaches alignedTarget start runL
  obtain ⟨r, rRun, rResult⟩ :=
    splitCallRun domain outsideBody outsideTarget rightSame noMiddleR firstR secondR range reaches alignedTarget start runR
  have equiv := checked l r lRun rRun
  have sameCall : (l.pc = site ∧ l.exit = none) ↔ (r.pc = site ∧ r.exit = none) := by
    rw [equiv.1, equiv.2.1]
  by_cases call : l.pc = site ∧ l.exit = none
  · rw [lResult, rResult, ite_eq_left call, ite_eq_left (sameCall.mp call)]
    exact callResultEquiv equiv
  · rw [lResult, rResult, ite_eq_right call, ite_eq_right (fun h => call (sameCall.mpr h))]
    exact equiv

end NoCompiler.Deployment.Link.RV64CallPair
