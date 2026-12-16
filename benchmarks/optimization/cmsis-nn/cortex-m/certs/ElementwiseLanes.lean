import NoCompiler.Rel.Symbolic.HandGoal

open NoCompiler NoCompiler.Rel

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem maskHalf (x : Word) :
    65535#64 &&& x = (x.setWidth 16).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simpa [Nat.and_comm, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64)] using
    Nat.and_two_pow_sub_one_eq_mod x.toNat 16

private def packHalf (lo hi : Word) : Word :=
  65535#64 &&& lo ||| 65536#64 * (65535#64 &&& hi)

private theorem packLow (lo hi : Word) :
    (packHalf lo hi).setWidth 16 = lo.setWidth 16 := by
  unfold packHalf
  rw [BitVec.mul_comm, show 65536#64 = BitVec.twoPow 64 16 from rfl, ← BitVec.shiftLeft_eq_mul_twoPow]
  simp only [maskHalf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem packHigh (lo hi : Word) :
    packHalf lo hi >>> 16 = 65535#64 &&& hi := by
  unfold packHalf
  rw [BitVec.mul_comm, show 65536#64 = BitVec.twoPow 64 16 from rfl, ← BitVec.shiftLeft_eq_mul_twoPow]
  simp only [maskHalf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft]
  by_cases h : i < 16
  · simp [h, show 16 + i < 64 by omega, show ¬ 16 + i < 16 by omega, hi]
  · simp [h, show ¬ 16 + i < 16 by omega]

private theorem packAdd (lo hi offset highOffset : Word) :
    packHalf (packHalf lo hi + offset) ((packHalf lo hi >>> 16) + highOffset) =
      packHalf (lo + offset) (hi + highOffset) := by
  change 65535#64 &&& (packHalf lo hi + offset) |||
      65536#64 * (65535#64 &&& ((packHalf lo hi >>> 16) + highOffset)) =
    65535#64 &&& (lo + offset) ||| 65536#64 * (65535#64 &&& (hi + highOffset))
  rw [packHigh]
  simp only [maskHalf, BitVec.setWidth_add _ _ (by decide : 16 ≤ 64),
    packLow, BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64)]
  simp

private theorem packAddComm (lo hi offset highOffset : Word) :
    packHalf (offset + packHalf lo hi) ((packHalf lo hi >>> 16) + highOffset) =
      packHalf (offset + lo) (hi + highOffset) := by
  rw [BitVec.add_comm offset, packAdd, BitVec.add_comm offset]

private theorem sumCancel (x : Word) : (x + 18446744073709551615#64 * x == 0#64) = true := by
  rw [show 18446744073709551615#64 = -1#64 from rfl, ← BitVec.neg_eq_neg_one_mul]
  simp [BitVec.add_neg_eq_sub]

private theorem packHalf_def (lo hi : Word) :
    packHalf lo hi = (65535#64 &&& lo ||| 65536#64 * (65535#64 &&& hi)) := rfl

private theorem sumCancelReverse (x : Word) :
    (18446744073709551615#64 * x + x == 0#64) = true := by
  rw [BitVec.add_comm]
  exact sumCancel x

set_option hygiene false in
macro "solvePackedAdd" : tactic => `(tactic| (
  goal_unfold
  first | have rejected := h.1 | have rejected := h
  simp only [← packHalf_def] at rejected
  simp only [packAdd, packAddComm] at rejected
  simp only [BitVec.add_comm] at rejected
  first | rw [sumCancel] at rejected | rw [sumCancelReverse] at rejected
  contradiction))

theorem goal_1 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul
    (.lit 0x1000000#64) (.var 6)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 6) (.lit
    0xffffffff#64)) 8))) 56)) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and
    (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64)
    (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or
    (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 6)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 6) (.lit 0xffffffff#64)) 8))) 16)) 56)))) (.ld NoCompiler.LdOp.lwu
    (.mvar 0) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 13) (.lit
    0x14#64)))))) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit
    0xffff#64) (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var
    6)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 6) (.lit 0xffffffff#64)) 8))) 56))
    (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 6)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 6) (.lit 0xffffffff#64)) 8))) 16)) 56)))) 16) (.sh NoCompiler.ShOp.srli
    (.ld NoCompiler.LdOp.lwu (.mvar 0) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop
    NoCompiler.ROp.add (.var 13) (.lit 0x14#64)))) 16))))) (.rop NoCompiler.ROp.mul (.lit
    0xffffffffffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop
    NoCompiler.ROp.add (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var
    6)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 6) (.lit 0xffffffff#64)) 8))) 56)
    (.ld NoCompiler.LdOp.lwu (.mvar 0) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop
    NoCompiler.ROp.add (.var 13) (.lit 0x14#64)))))) (.rop NoCompiler.ROp.mul (.lit 0x10000#64)
    (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli
    (.ld NoCompiler.LdOp.lwu (.mvar 0) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop
    NoCompiler.ROp.add (.var 13) (.lit 0x14#64)))) 16) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit
    0x1000000#64) (.var 6)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 6) (.lit
    0xffffffff#64)) 8))) 16)) 56))))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.bltu (.lit
    0xffffff00#64) (.var 13)), false)] := by
  solvePackedAdd


theorem goal_2 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 6)) 56)) (.rop NoCompiler.ROp.mul (.lit
    0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 6) (.lit 0xffffffff#64)) 16)) 56)))) (.ld NoCompiler.LdOp.lwu (.mvar 0)
    (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 13) (.lit
    0x14#64)))))) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit
    0xffff#64) (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.var 6)) 56)) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 6) (.lit
    0xffffffff#64)) 16)) 56)))) 16) (.sh NoCompiler.ShOp.srli (.ld NoCompiler.LdOp.lwu (.mvar 0)
    (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 13) (.lit
    0x14#64)))) 16))))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 6)) 56) (.ld
    NoCompiler.LdOp.lwu (.mvar 0) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop
    NoCompiler.ROp.add (.var 13) (.lit 0x14#64)))))) (.rop NoCompiler.ROp.mul (.lit 0x10000#64)
    (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli
    (.ld NoCompiler.LdOp.lwu (.mvar 0) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop
    NoCompiler.ROp.add (.var 13) (.lit 0x14#64)))) 16) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 6) (.lit 0xffffffff#64)) 16)) 56))))))) (.lit 0x0#64)), false), ((.br
    NoCompiler.BrOp.bltu (.lit 0xffffff00#64) (.var 13)), false)] := by
  solvePackedAdd


theorem goal_3 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var 0)
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai
    (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 7)) 56)) (.rop NoCompiler.ROp.mul
    (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 7) (.lit 0xffffffff#64)) 16)) 56)))))) (.rop NoCompiler.ROp.mul (.lit
    0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 7)) 56)) (.rop
    NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 7) (.lit 0xffffffff#64)) 16)) 56)))) 16)
    (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 16))))) (.rop
    NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and
    (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var 0) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 7)) 56))) (.rop NoCompiler.ROp.mul (.lit
    0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 16) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 7) (.lit 0xffffffff#64)) 16)) 56)))))))
    (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.bltu (.lit 0xffffff00#64) (.var 13)), false)] :=
    by
  solvePackedAdd


theorem goal_4 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var 0)
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai
    (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 7)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 7) (.lit 0xffffffff#64)) 8))) 56)) (.rop NoCompiler.ROp.mul (.lit
    0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit
    0x1000000#64) (.var 7)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 7) (.lit
    0xffffffff#64)) 8))) 16)) 56)))))) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul
    (.lit 0x1000000#64) (.var 7)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 7) (.lit
    0xffffffff#64)) 8))) 56)) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and
    (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64)
    (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or
    (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 7)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 7) (.lit 0xffffffff#64)) 8))) 16)) 56)))) 16) (.sh NoCompiler.ShOp.srli
    (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 16))))) (.rop NoCompiler.ROp.mul (.lit
    0xffffffffffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop
    NoCompiler.ROp.add (.var 0) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var
    7)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 7) (.lit 0xffffffff#64)) 8))) 56)))
    (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop
    NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit
    0xffffffff#64)) 16) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64)
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 7)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 7) (.lit 0xffffffff#64)) 8))) 16)) 56)))))))
    (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.bltu (.lit 0xffffff00#64) (.var 13)), false)] :=
    by
  solvePackedAdd


private theorem packLowAdd (lo hi offset : Word) :
    65535#64 &&& (offset + packHalf lo hi) = 65535#64 &&& (offset + lo) := by
  simp only [maskHalf, BitVec.setWidth_add _ _ (by decide : 16 ≤ 64), packLow]

private theorem byteHalf (x : Word) : 255#64 &&& (65535#64 &&& x) = 255#64 &&& x := by
  rw [← BitVec.and_assoc]
  rfl

private theorem packByteAdd (lo hi offset : Word) :
    255#64 &&& (offset + packHalf lo hi) = 255#64 &&& (offset + lo) := by
  rw [← byteHalf (offset + packHalf lo hi), packLowAdd, byteHalf]

private theorem packHighAdd (lo hi offset : Word) :
    packHalf lo ((65535#64 &&& hi) + offset) = packHalf lo (hi + offset) := by
  simp [packHalf, maskHalf, BitVec.setWidth_add _ _ (by decide : 16 ≤ 64)]

set_option hygiene false in
macro "solvePackedCut" : tactic => `(tactic| (
  goal_unfold
  first | have rejected := h.1 | have rejected := h
  simp only [← packHalf_def] at rejected
  simp only [packAdd, packAddComm, packLowAdd, packByteAdd] at rejected
  try simp only [packHigh, packHighAdd] at rejected
  simp only [BitVec.add_comm] at rejected
  first | rw [sumCancel] at rejected | rw [sumCancelReverse] at rejected
  contradiction))

theorem cut_goal_1 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add
    (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var 1) (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 0)) 56)) (.rop NoCompiler.ROp.mul (.lit
    0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 16)) 56)))))) (.rop NoCompiler.ROp.mul (.lit
    0xffffffffffffffff#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var
    1) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 0))
    56))))) (.lit 0x0#64)), false)] := by
  solvePackedCut


theorem cut_goal_2 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var
    1) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai
    (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 0)) 56)) (.rop NoCompiler.ROp.mul
    (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 16)) 56)))))) (.rop NoCompiler.ROp.mul (.lit
    0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 0)) 56)) (.rop
    NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 16)) 56)))) 16)
    (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 1) (.lit 0xffffffff#64)) 16))))) (.rop
    NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and
    (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var 1) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 0)) 56))) (.rop NoCompiler.ROp.mul (.lit
    0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 1) (.lit 0xffffffff#64)) 16) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 16)) 56)))))))
    (.lit 0x0#64)), false)] := by
  solvePackedCut


theorem cut_goal_3 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add
    (.rop NoCompiler.ROp.and (.lit 0xff#64) (.rop NoCompiler.ROp.add (.var 1) (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul
    (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit
    0xffffffff#64)) 8))) 56)) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and
    (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64)
    (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or
    (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))))) (.rop NoCompiler.ROp.mul
    (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.and (.lit 0xff#64) (.rop NoCompiler.ROp.add
    (.var 1) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 56))))) (.lit
    0x0#64)), false)] := by
  solvePackedCut


theorem cut_goal_4 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add
    (.rop NoCompiler.ROp.and (.lit 0xff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var 1) (.rop NoCompiler.ROp.or
    (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul
    (.lit 0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64)
    (.var 0)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8)))
    56)) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))))) (.rop NoCompiler.ROp.mul
    (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 56)) (.rop
    NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))) 16) (.sh NoCompiler.ShOp.srli
    (.rop NoCompiler.ROp.and (.var 1) (.lit 0xffffffff#64)) 16))))) 8)) (.rop NoCompiler.ROp.mul
    (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.and (.lit 0xff#64) (.sh NoCompiler.ShOp.srli
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var
    1) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 56))) (.rop
    NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop
    NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 1) (.lit
    0xffffffff#64)) 16) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64)
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))))
    8)))) (.lit 0x0#64)), false)] := by
  solvePackedCut


theorem cut_goal_5 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add
    (.rop NoCompiler.ROp.and (.lit 0xff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var 1) (.rop NoCompiler.ROp.or
    (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul
    (.lit 0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64)
    (.var 0)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8)))
    56)) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))))) (.rop NoCompiler.ROp.mul
    (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 56)) (.rop
    NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))) 16) (.sh NoCompiler.ShOp.srli
    (.rop NoCompiler.ROp.and (.var 1) (.lit 0xffffffff#64)) 16))))) 16)) (.rop NoCompiler.ROp.mul
    (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.and (.lit 0xff#64) (.sh NoCompiler.ShOp.srli
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var
    1) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 56))) (.rop
    NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop
    NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 1) (.lit
    0xffffffff#64)) 16) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64)
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))))
    16)))) (.lit 0x0#64)), false)] := by
  solvePackedCut


theorem cut_goal_6 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add
    (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64)
    (.rop NoCompiler.ROp.add (.var 1) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit
    0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 56)) (.rop
    NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))))) (.rop NoCompiler.ROp.mul
    (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 56)) (.rop
    NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))) 16) (.sh NoCompiler.ShOp.srli
    (.rop NoCompiler.ROp.and (.var 1) (.lit 0xffffffff#64)) 16))))) 24) (.rop NoCompiler.ROp.mul
    (.lit 0xffffffffffffffff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var 1) (.sh NoCompiler.ShOp.srai
    (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 56))) (.rop NoCompiler.ROp.mul (.lit
    0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 1) (.lit 0xffffffff#64)) 16) (.sh
    NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56))))) 24))) (.lit 0x0#64)),
    false)] := by
  solvePackedCut


theorem cut_goal_7 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add
    (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.sll (.rop NoCompiler.ROp.and
    (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var 1) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.var 0)) 56)) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit
    0xffffffff#64)) 16)) 56)))))) (.rop NoCompiler.ROp.and (.var 11) (.lit 0xff#64)))) (.rop
    NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64)
    (.rop NoCompiler.ROp.sll (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add
    (.var 1) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var
    0)) 56))) (.rop NoCompiler.ROp.and (.var 11) (.lit 0xff#64)))))) (.lit 0x0#64)), false)] := by
  solvePackedCut


theorem cut_goal_8 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.var
    1) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai
    (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 56)) (.rop NoCompiler.ROp.mul (.lit
    0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit
    0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit
    0xffffffff#64)) 8))) 16)) 56)))))) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul
    (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit
    0xffffffff#64)) 8))) 56)) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and
    (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64)
    (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or
    (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))) 16) (.sh NoCompiler.ShOp.srli
    (.rop NoCompiler.ROp.and (.var 1) (.lit 0xffffffff#64)) 16))))) (.rop NoCompiler.ROp.mul (.lit
    0xffffffffffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop
    NoCompiler.ROp.add (.var 1) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var
    0)) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 56)))
    (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop
    NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 1) (.lit
    0xffffffff#64)) 16) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64)
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.mul (.lit 0x1000000#64) (.var 0)) (.sh
    NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 0) (.lit 0xffffffff#64)) 8))) 16)) 56)))))))
    (.lit 0x0#64)), false)] := by
  solvePackedCut

theorem cut_goal_9 : NoCompiler.Rel.HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add
    (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.rop
    NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 201)) 56)) (.rop NoCompiler.ROp.mul (.lit
    0x10000#64) (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop
    NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop
    NoCompiler.ROp.and (.var 201) (.lit 0xffffffff#64)) 16)) 56)))) (.ld NoCompiler.LdOp.lwu (.mvar
    1) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 13) (.lit
    0x8#64)))))) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit
    0xffff#64) (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.or (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.var 201)) 56)) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop
    NoCompiler.ROp.and (.lit 0xffff#64) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit
    0x100000000000000#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 201) (.lit
    0xffffffff#64)) 16)) 56)))) 16) (.sh NoCompiler.ShOp.srli (.ld NoCompiler.LdOp.lwu (.mvar 1)
    (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 13) (.lit
    0x8#64)))) 16))))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.or
    (.rop NoCompiler.ROp.and (.lit 0xffff#64) (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srai
    (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64) (.var 201)) 56) (.ld NoCompiler.LdOp.lwu
    (.mvar 1) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 13) (.lit
    0x8#64)))))) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rop NoCompiler.ROp.and (.lit
    0xffff#64) (.rop NoCompiler.ROp.add (.sh NoCompiler.ShOp.srli (.ld NoCompiler.LdOp.lwu (.mvar 1)
    (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 13) (.lit
    0x8#64)))) 16) (.sh NoCompiler.ShOp.srai (.rop NoCompiler.ROp.mul (.lit 0x100000000000000#64)
    (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.var 201) (.lit 0xffffffff#64)) 16))
    56))))))) (.lit 0x0#64)), false)] := by
  solvePackedCut
