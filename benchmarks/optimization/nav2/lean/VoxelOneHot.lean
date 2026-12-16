import NoCompiler.Rel.Symbolic.HandGoal
open NoCompiler

open NoCompiler.Rel

private def countBitTerm (t : Tm) : Nat → Tm
  | 0 => .rop .and t (.lit 1)
  | n + 1 => .rop .and (.lit 1) (.sh .srli t (n + 1))

private def countWordTerm (t : Tm) : Nat → Tm
  | 0 => countBitTerm t 0
  | n + 1 => .rop .add (countWordTerm t n) (countBitTerm t (n + 1))

private def countBitWord (x : Word) : Nat → Word
  | 0 => x &&& 1
  | n + 1 => 1 &&& (x >>> (n + 1))

private def countWord (x : Word) : Nat → Word
  | 0 => countBitWord x 0
  | n + 1 => countWord x n + countBitWord x (n + 1)

private theorem countBitTerm_W (ρ : Env) (t : Tm) (n : Nat) :
    (countBitTerm t n).W ρ = countBitWord (t.W ρ) n := by
  cases n <;> rfl

private theorem countWordTerm_W (ρ : Env) (t : Tm) (n : Nat) :
    (countWordTerm t n).W ρ = countWord (t.W ρ) n := by
  induction n with
  | zero => exact countBitTerm_W ρ t 0
  | succ n ih =>
    simp only [countWordTerm, countWord, Tm.W_rop, evalR, ih, countBitTerm_W]

private def rawPopSum (x : Word) : Word := countWord x 31

private theorem countWordTerm32_W (ρ : Env) (t : Tm) :
    (countWordTerm t 31).W ρ = rawPopSum (t.W ρ) := countWordTerm_W ρ t 31

theorem rawPopSum8 (x : Word) :
    (rawPopSum x).setWidth 8 = (x.setWidth 32).cpop.setWidth 8 := by
  simp only [rawPopSum, countWord, countBitWord, fun (a b : Word) => BitVec.setWidth_add (i := 8) a b (by decide)]
  bv_decide (config := { timeout := 45 })

private theorem oneHot32 (x : BitVec 32) (h : x ≠ 0) :
    (x.cpop == 1#32) = ((x &&& (x - 1#32)) == 0#32) := by
  bv_decide

private theorem byteIsOne (x : Word) :
    ((255#64 &&& x) + 18446744073709551615#64 == 0#64) = (x.setWidth 8 == 1#8) := by
  bv_decide

private theorem cpopIsOne (x : BitVec 32) : (x.cpop.setWidth 8 == 1#8) = (x.cpop == 1#32) := by
  bv_decide

private theorem clearLowest (x : Word) :
    ((4294967295#64 &&& (x &&& (x + 18446744073709551615#64))) == 0#64) =
      ((x.setWidth 32 &&& (x.setWidth 32 - 1#32)) == 0#32) := by
  bv_decide

private theorem branchMatches (x : Word) (hnz : (x == 0#64) = false)
    (hwide : (4294967295#64).ult x = false) :
    ((255#64 &&& rawPopSum x) + 18446744073709551615#64 == 0#64) =
      ((4294967295#64 &&& (x &&& (x + 18446744073709551615#64))) == 0#64) := by
  have hnz32 : x.setWidth 32 ≠ 0 := by bv_decide
  rw [byteIsOne, rawPopSum8, cpopIsOne, oneHot32 _ hnz32, clearLowest]

private theorem selfDifference (x : Word) :
    (x + 18446744073709551615#64 * x == 0#64) = true := by
  have h : 18446744073709551615#64 * x = -x := (BitVec.neg_eq_neg_one_mul x).symm
  rw [h, BitVec.add_right_neg]
  simp

private def popOneTest (t : Tm) : Tm :=
  .br .beq (.rop .add (.rop .and (.lit 255) (countWordTerm t 31)) (.lit (-1))) (.lit 0)

private def clearOneTest (t : Tm) : Tm :=
  .br .beq (.rop .and (.lit 0xffffffff) (.rop .and t (.rop .add t (.lit (-1))))) (.lit 0)

private def classify (test : Tm) : Tm :=
  .rop .and (.lit 0xffffffff) (.rop .add (.b2w (.bnot test)) (.lit 1))

private def compareTests (p q : Tm) : Tm :=
  .br .beq (.rop .add (classify p)
    (.rop .mul (.lit (-1)) (classify q))) (.lit 0)

private def compareClassifications (t : Tm) : Tm :=
  compareTests (popOneTest t) (clearOneTest t)

private theorem popOneTest_B (ρ : Env) (t : Tm) :
    (popOneTest t).B ρ = ((255#64 &&& rawPopSum (t.W ρ)) + (-1#64) == 0#64) := by
  unfold popOneTest
  rw [Tm.B_br, Tm.W_rop, Tm.W_rop, countWordTerm32_W]
  rfl

private theorem clearOneTest_B (ρ : Env) (t : Tm) :
    (clearOneTest t).B ρ = ((4294967295#64 &&& (t.W ρ &&& (t.W ρ + (-1#64)))) == 0#64) := rfl

private theorem classify_W (ρ : Env) (test : Tm) :
    (classify test).W ρ = (4294967295#64 &&& (bool64 (!(test.B ρ)) + 1#64)) := rfl


private theorem testsAgree (ρ : Env) (t : Tm)
    (nonzero : (t.W ρ == 0#64) = false) (bounded : (4294967295#64).ult (t.W ρ) = false) :
    (popOneTest t).B ρ = (clearOneTest t).B ρ :=
  (popOneTest_B ρ t).trans ((branchMatches (t.W ρ) nonzero bounded).trans (clearOneTest_B ρ t).symm)

private def classWord (b : Bool) : Word := 4294967295#64 &&& (bool64 (!b) + 1#64)
private def diffClass (a b : Bool) : Bool :=
  (classWord a + (-1 : Word) * classWord b == (0 : Word))
private theorem compareMeaning (ρ : Env) (p q : Tm) :
    (compareTests p q).B ρ = diffClass (p.B ρ) (q.B ρ) := by
  unfold compareTests diffClass classWord
  simp only [Tm.B_br, Tm.W_rop, Tm.W_lit, evalR, evalBr, classify_W]

private theorem diffClassEq (a b : Bool) (h : a = b) : diffClass a b = true := by
  subst b
  exact selfDifference (classWord a)

private theorem compareClassifications_B (ρ : Env) (t : Tm)
    (nonzero : (t.W ρ == 0#64) = false) (bounded : (4294967295#64).ult (t.W ρ) = false) :
    (compareClassifications t).B ρ = true :=
  (compareMeaning ρ (popOneTest t) (clearOneTest t)).trans
    (diffClassEq _ _ (testsAgree ρ t nonzero bounded))

theorem voxelOneHot : HandGoal [
    (compareClassifications (.var 0), false),
    (.br .beq (.var 0) (.lit 0), false),
    (.br .bltu (.lit 0xffffffff) (.var 0), false)] := by
  intro ρ h
  have differing := h (compareClassifications (.var 0), false) (List.mem_cons_self ..)
  have nonzero : ((Tm.var 0).W ρ == 0#64) = false :=
    h (.br .beq (.var 0) (.lit 0), false) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have bounded : (4294967295#64).ult ((Tm.var 0).W ρ) = false :=
    h (.br .bltu (.lit 0xffffffff) (.var 0), false)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact Bool.false_ne_true (differing.symm.trans (compareClassifications_B ρ (.var 0) nonzero bounded))
