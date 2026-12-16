import NoCompiler.Deployment.Link.RV64Object
import NoCompiler.ISA.RV64.Rel.Equiv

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
theorem transfer {code : Code} {p : Perm} {s : State} {target : Word}
    (delta : BitVec 32) (range : delta.slt 0x7ffff800#32)
    (reaches : s.pc + delta.signExtend 64 = target)
    (alignedTarget : aligned target 4) (live : s.exit = none)
    (first : code.fetch s.pc = some (fixAuipc 0x97 delta))
    (second : code.fetch (s.pc + 4) = some (fixJalr 0x000080e7 delta)) :
    ∃ mid, Step code p s mid ∧ Step code p mid ((s.setReg Reg.ra (s.pc + 8)).setPc target) := by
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
  refine ⟨hi, .exec live h₀ trivial a, .exec live h₁ trivial ?_⟩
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
  obtain ⟨pc, status, trace, registers, memory⟩ := equiv
  obtain ⟨a, step0L, step1L⟩ := transfer delta range reaches alignedTarget live firstL secondL
  obtain ⟨b, step0R, step1R⟩ :=
    transfer delta range (pc ▸ reaches) alignedTarget (status ▸ live) firstR secondR
  refine ⟨a, b, _, _, step0L, step1L, step0R, step1R, rfl, rfl, rfl, status, trace, ?_, memory⟩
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

end NoCompiler.Deployment.Link.RV64CallPair
