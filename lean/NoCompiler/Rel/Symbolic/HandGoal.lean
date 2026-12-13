import NoCompiler.Rel.Symbolic.Arithmetic.Decide
import Std.Tactic.BVDecide

/-! # Hand-supplied lemmas and goals: tactics

A goal of the path checker (`HandGoal`, `Rel/Arith.lean`) is a list of literals over terms. These
helpers unfold it to facts about machine words: `goal_unfold` introduces the environment and the
literals (`h`), and rewrites the terms' semantics; the shifts by a register amount become shifts
by a bit-vector (the form `bv_decide` takes). `prove` tries `goal_unfold; bv_decide` (native
proofs) and `goal_unfold; bv_omega` on each goal before it asks for a proof by hand. -/

namespace NoCompiler.Rel.GoalBv

theorem and63 (n : Nat) : n &&& 63 = n % 64 := by
  have := Nat.and_two_pow_sub_one_eq_mod n 6; simpa using this
theorem and31 (n : Nat) : n &&& 31 = n % 32 := by
  have := Nat.and_two_pow_sub_one_eq_mod n 5; simpa using this

theorem sll_amt (x y : BitVec 64) : x <<< (y.toNat % 64) = x <<< (y &&& 63#64) := by
  rw [BitVec.shiftLeft_eq']; congr 1
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, and63, and31]
theorem srl_amt (x y : BitVec 64) : x >>> (y.toNat % 64) = x >>> (y &&& 63#64) := by
  rw [BitVec.ushiftRight_eq']; congr 1
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, and63, and31]
theorem sra_amt (x y : BitVec 64) : x.sshiftRight (y.toNat % 64) = x.sshiftRight' (y &&& 63#64) := by
  simp only [BitVec.sshiftRight', BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod,
    Nat.reducePow, and63, and31]
theorem sll32_amt (x y : BitVec 32) : x <<< (y.toNat % 32) = x <<< (y &&& 31#32) := by
  rw [BitVec.shiftLeft_eq']; congr 1
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, and63, and31]
theorem srl32_amt (x y : BitVec 32) : x >>> (y.toNat % 32) = x >>> (y &&& 31#32) := by
  rw [BitVec.ushiftRight_eq']; congr 1
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, and63, and31]
theorem sra32_amt (x y : BitVec 32) : x.sshiftRight (y.toNat % 32) = x.sshiftRight' (y &&& 31#32) := by
  simp only [BitVec.sshiftRight', BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod,
    Nat.reducePow, and63, and31]

/-- An `ite` term's word, at the term level: unfolding `Tm.eval` first leaves nested
    `(if … then V.w a else V.w b).W` that no rewrite reaches (`bv_decide` then abstracts them). -/
theorem tm_W_ite (ρ : Env) (c a b : Tm) :
    (Tm.ite c a b).W ρ = bif c.B ρ then a.W ρ else b.W ρ := by
  unfold Tm.W Tm.B
  show (if (c.eval ρ).B = true then a.eval ρ else b.eval ρ).W = _
  cases (c.eval ρ).B <;> rfl

/-- Narrow unsigned loads are zero-extended bytes, halfwords and words (`bv_decide` abstracts a
    load as an opaque word; this keeps its high bits zero). -/
theorem loadVal_lbu (m : Word → Byte) (a : Word) :
    loadVal .lbu m a = (BitVec.ofNat 8 (Machine.readLE m a 1)).setWidth 64 := by
  have h := Machine.readLE_lt m a 1
  apply BitVec.eq_of_toNat_eq
  simp only [loadVal, NoCompiler.read8, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at *
  omega
theorem loadVal_lhu (m : Word → Byte) (a : Word) :
    loadVal .lhu m a = (BitVec.ofNat 16 (Machine.readLE m a 2)).setWidth 64 := by
  have h := Machine.readLE_lt m a 2
  apply BitVec.eq_of_toNat_eq
  simp only [loadVal, NoCompiler.read16, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at *
  omega
theorem loadVal_lwu (m : Word → Byte) (a : Word) :
    loadVal .lwu m a = (BitVec.ofNat 32 (Machine.readLE m a 4)).setWidth 64 := by
  have h := Machine.readLE_lt m a 4
  apply BitVec.eq_of_toNat_eq
  simp only [loadVal, NoCompiler.read32, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at *
  omega

theorem W_ite (c : Bool) (x y : V) : (if c = true then x else y).W = if c = true then x.W else y.W := by
  cases c <;> rfl
theorem B_ite (c : Bool) (x y : V) : (if c = true then x else y).B = if c = true then x.B else y.B := by
  cases c <;> rfl

end NoCompiler.Rel.GoalBv

set_option hygiene false in
/-- Introduce a goal's environment `ρ` and literals `h`, and unfold the terms to words. -/
macro "goal_unfold" : tactic => `(tactic| (
  intro ρ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  try simp only [NoCompiler.Rel.GoalBv.tm_W_ite, NoCompiler.Rel.Tm.W_lit, NoCompiler.Rel.Tm.W_rop,
    NoCompiler.Rel.Tm.W_rwop, NoCompiler.Rel.Tm.W_uop, NoCompiler.Rel.Tm.W_sh,
    NoCompiler.Rel.Tm.W_shw, NoCompiler.Rel.Tm.W_ld, NoCompiler.Rel.Tm.W_b2w,
    NoCompiler.Rel.Tm.B_blit, NoCompiler.Rel.Tm.B_br, NoCompiler.Rel.Tm.B_bnot,
    NoCompiler.Rel.Tm.M_mvar, NoCompiler.Rel.Tm.W_var, NoCompiler.Rel.Tm.W_hv] at h
  -- equal addresses written differently become one atom; narrow loads keep their high bits zero
  try simp only [BitVec.add_assoc, BitVec.add_comm, BitVec.add_left_comm] at h
  try simp only [NoCompiler.Rel.GoalBv.loadVal_lbu, NoCompiler.Rel.GoalBv.loadVal_lhu,
    NoCompiler.Rel.GoalBv.loadVal_lwu] at h
  try simp only [NoCompiler.Rel.Tm.B, NoCompiler.Rel.Tm.W, NoCompiler.Rel.Tm.eval,
    NoCompiler.Rel.V.B_b, NoCompiler.Rel.V.W_w, NoCompiler.evalBr, NoCompiler.evalR,
    NoCompiler.evalRW, NoCompiler.evalU, NoCompiler.w32, NoCompiler.evalSh, NoCompiler.evalShW,
    NoCompiler.bool64, NoCompiler.sext32, NoCompiler.zext32, NoCompiler.mulhUU,
    NoCompiler.Rel.GoalBv.sll_amt, NoCompiler.Rel.GoalBv.srl_amt, NoCompiler.Rel.GoalBv.sra_amt,
    NoCompiler.Rel.GoalBv.sll32_amt, NoCompiler.Rel.GoalBv.srl32_amt,
    NoCompiler.Rel.GoalBv.sra32_amt, NoCompiler.Rel.GoalBv.W_ite, NoCompiler.Rel.GoalBv.B_ite] at h))
