import NoCompiler.Rel.Symbolic.HandGoal

/-! Bounds for the one-sided NEON costmap experiment. These refute individual
checker obligations, including the equality between the machine's 32-bit
row width and the subtraction of the two non-wrapping column indices. -/
open NoCompiler NoCompiler.Rel

private theorem maskedLE (x mask : BitVec 64) : mask.ult (mask &&& x) = false := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_and, decide_eq_false_iff_not]
  exact Nat.not_lt_of_ge Nat.and_le_left

theorem nav2_masked_bound :
    HandGoal [((.bnot (.br NoCompiler.BrOp.bltu (.lit 0xffffffff#64) (.rop NoCompiler.ROp.and (.lit
      0xffffffff#64) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64)
      (.var 22)) (.var 24))))), false)] := by
  goal_unfold
  have hs := maskedLE (18446744073709551615#64 * ρ.w 22 + ρ.w 24) 4294967295#64
  simp only [hs, Bool.not_false] at h
  contradiction

theorem nav2_masked_row :
    HandGoal [((.bnot (.br NoCompiler.BrOp.bltu (.lit 0xffffffff#64) (.rop NoCompiler.ROp.and (.lit
      0xffffffff#64) (.rop NoCompiler.ROp.add (.var 22) (.rop NoCompiler.ROp.mul (.var 0) (.var
      21)))))), false)] := by
  goal_unfold
  have hs := maskedLE (ρ.w 22 + ρ.w 0 * ρ.w 21) 4294967295#64
  simp only [hs, Bool.not_false] at h
  contradiction

theorem nav2_masked_step :
    HandGoal [((.bnot (.br NoCompiler.BrOp.bltu (.lit 0xffffffff#64) (.rop NoCompiler.ROp.and (.lit
      0xffffffff#64) (.rop NoCompiler.ROp.add (.var 0) (.var 201))))), false)] := by
  goal_unfold
  simp only [maskedLE, Bool.not_false] at h
  contradiction

theorem nav2_masked_index :
    HandGoal [((.bnot (.br NoCompiler.BrOp.bltu (.var 201) (.rop NoCompiler.ROp.and (.lit
      0xffffffff#64) (.rop NoCompiler.ROp.add (.var 200) (.var 201))))), false), ((.br
      NoCompiler.BrOp.bltu (.rop NoCompiler.ROp.and (.var 201) (.lit 0xffffffff#64)) (.rop
      NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 200) (.var 201)))),
      false), ((.br NoCompiler.BrOp.bltu (.lit 0xffffffff#64) (.var 201)), false)] := by
  goal_unfold
  obtain ⟨hit, miss, bound⟩ := h
  have hb : (ρ.w 201).toNat < 2 ^ 32 := by
    rw [BitVec.ult_eq_decide] at bound
    have := Nat.le_of_not_lt (of_decide_eq_false bound)
    exact Nat.lt_succ_of_le this
  have hm : ρ.w 201 &&& 4294967295#64 = ρ.w 201 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (4294967295#64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
  rw [hm] at miss
  rw [miss] at hit
  contradiction

private theorem widthPreserved (delta endCol : BitVec 64)
    (endBound : (4294967295#64).ult endCol = false)
    (noWrap : (endCol &&& 4294967295#64).ult (4294967295#64 &&& (delta + endCol)) = false) :
    endCol - (4294967295#64 &&& (delta + endCol)) = 4294967295#64 &&& -delta := by
  bv_decide

theorem nav2_masked_width :
    HandGoal [((.br NoCompiler.BrOp.bltu (.lit 0x10#64) (.rop NoCompiler.ROp.add (.var 201) (.rop
      NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64)
      (.rop NoCompiler.ROp.add (.var 200) (.var 201)))))), false), ((.br NoCompiler.BrOp.bltu (.rop
      NoCompiler.ROp.and (.var 201) (.lit 0xffffffff#64)) (.rop NoCompiler.ROp.and (.lit
      0xffffffff#64) (.rop NoCompiler.ROp.add (.var 200) (.var 201)))), false), ((.br
      NoCompiler.BrOp.bltu (.lit 0x10#64) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop
      NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 200)))), true), ((.br
      NoCompiler.BrOp.bltu (.lit 0xffffffff#64) (.var 201)), false)] := by
  goal_unfold
  obtain ⟨short, noWrap, long, endBound⟩ := h
  have negMul (x : BitVec 64) : 18446744073709551615#64 * x = -x :=
    (BitVec.neg_eq_neg_one_mul x).symm
  rw [negMul, ← BitVec.sub_eq_add_neg, widthPreserved _ _ endBound noWrap] at short
  rw [negMul, short] at long
  contradiction
/-- The scalar merge and the NEON add/max/sub sequence agree on one byte,
including both uses of 255 as the unknown-cost sentinel. -/
theorem merge_byte_eq_neon (master layer : BitVec 8) :
    (if layer == 255#8 then master
      else if master == 255#8 || master.ult layer then layer else master) =
      ((if (master + 1#8).ult (layer + 1#8) then layer + 1#8 else master + 1#8) - 1#8) := by
  bv_decide

/-- The 16 lanes at two distinct vector ranks never address the same byte.
The base is shared and may wrap. The rank and lane fit in disjoint bits. -/
theorem merge_visit_addresses_ne (base rankA rankB laneA laneB : BitVec 64)
    (rankABound : rankA.ult 1152921504606846976#64 = true)
    (rankBBound : rankB.ult 1152921504606846976#64 = true)
    (laneABound : laneA.ult 16#64 = true)
    (laneBBound : laneB.ult 16#64 = true)
    (rankNe : rankA ≠ rankB) :
    base + 16#64 * rankA + laneA ≠ base + 16#64 * rankB + laneB := by
  bv_decide

/-- The one-sided guard separates the two row bases. The pointer and width
bounds keep the guard's addition from wrapping. -/
theorem merge_guard_bases_ne (layer master width : Word)
    (layerBound : layer.ult 0x1000000000000#64 = true)
    (widthBound : width.ult 0x100000000#64 = true)
    (guard : master.ult (layer + width + 8) = false) :
    layer ≠ master := by
  bv_decide
