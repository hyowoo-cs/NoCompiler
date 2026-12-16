import NoCompiler.Rel.Symbolic.HandGoal

open NoCompiler NoCompiler.Rel

private def pending : Tm := .ld .lwu (.mvar 0) (.rop .add (.var 20) (.lit 20))
private def byte : Tm := .ld .lbu (.mvar 0) (.rop .add (.var 20) (.lit 24))
private def cache : Tm := .ld .ld (.mvar 0) (.rop .add (.var 20) (.lit 32))
private def payload : Tm := .rwop .srlw byte (.rop .add pending (.lit (-1)))
private def extra : Tm :=
  .rop .sll cache (.rop .add (.rop .mul (.lit (-1)) pending) (.lit 9))

private def masked32 (t : Tm) : Tm := .rop .and (.lit 0xffffffff) t
private def bitTest (t : Tm) : Tm :=
  .br .beq (.rop .add (.rop .and (.lit 1) t) (.lit (-1))) (.lit 0)

private def small : Tm := .br .bltu (.lit 8) pending
private def shortTest : Tm := bitTest payload
private def longTest : Tm := bitTest (.rop .or (masked32 extra) (masked32 payload))

private theorem shiftAmountNonzero (n : Word) (h : (8 : Word).ult n = false) :
    (((-1 : Word) * n + 9) &&& 63) ≠ 0 := by
  have hn : (-1 : Word) * n = -n := (BitVec.neg_eq_neg_one_mul n).symm
  rw [hn]
  bv_decide

private theorem lowShiftZero (cache amount : Word) (hn : amount ≠ 0) :
    1 &&& (cache <<< amount) = 0 := by
  have hp : 0 < amount.toNat := Nat.pos_of_ne_zero (fun h => hn (BitVec.eq_of_toNat_eq h))
  apply BitVec.eq_of_getLsbD_eq
  intro i
  by_cases hi : i = 0
  · subst i
    simp [hp]
  · simp [hi]

private theorem extraLowZero (ρ : Env) (h : small.B ρ = false) : 1 &&& extra.W ρ = 0 := by
  have hs : (8 : Word).ult (pending.W ρ) = false := h
  have hn := shiftAmountNonzero (pending.W ρ) hs
  change 1 &&& (cache.W ρ <<< (((-1 : Word) * pending.W ρ + 9).toNat % 64)) = 0
  rw [GoalBv.sll_amt]
  exact lowShiftZero _ _ hn

private theorem lowMerge (value extra : Word) (h : 1 &&& extra = 0) :
    1 &&& ((4294967295 &&& extra) ||| (4294967295 &&& value)) = 1 &&& value := by
  simp only [BitVec.and_or_distrib_left, ← BitVec.and_assoc,
    show (1 : Word) &&& 4294967295 = 1 from rfl, h]
  exact @BitVec.zero_or 64 (1 &&& value)

private theorem ropLeftCongr (ρ : Env) (op : ROp) (a b k : Tm)
    (h : a.W ρ = b.W ρ) : (Tm.rop op a k).W ρ = (Tm.rop op b k).W ρ :=
  (Tm.W_rop ρ op a k).trans ((congrArg (fun x => evalR op x (k.W ρ)) h).trans (Tm.W_rop ρ op b k).symm)

private theorem brLeftCongr (ρ : Env) (op : BrOp) (a b k : Tm)
    (h : a.W ρ = b.W ρ) : (Tm.br op a k).B ρ = (Tm.br op b k).B ρ :=
  (Tm.B_br ρ op a k).trans ((congrArg (fun x => evalBr op x (k.W ρ)) h).trans (Tm.B_br ρ op b k).symm)

private theorem bitTestCongr (ρ : Env) (t u : Tm)
    (equalLow : (1 : Word) &&& t.W ρ = 1 &&& u.W ρ) :
    (bitTest t).B ρ = (bitTest u).B ρ :=
  brLeftCongr ρ .beq _ _ (.lit 0) (ropLeftCongr ρ .add _ _ (.lit (-1)) equalLow)

private theorem firstTestsAgree (ρ : Env) (h : small.B ρ = false) :
    longTest.B ρ = shortTest.B ρ := by
  apply bitTestCongr
  simp only [masked32, Tm.W_rop, Tm.W_lit, evalR]
  exact lowMerge _ _ (extraLowZero ρ h)

theorem nalFirstZero : HandGoal [(shortTest, false), (longTest, true), (small, false)] := by
  intro ρ h
  have hshort := h (shortTest, false) (List.mem_cons_self ..)
  have hlong := h (longTest, true) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hsmall := h (small, false) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact Bool.false_ne_true (hshort.symm.trans ((firstTestsAgree ρ hsmall).symm.trans hlong))

theorem nalFirstOne : HandGoal [(shortTest, true), (longTest, false), (small, false)] := by
  intro ρ h
  have hshort := h (shortTest, true) (List.mem_cons_self ..)
  have hlong := h (longTest, false) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hsmall := h (small, false) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact Bool.false_ne_true (hlong.symm.trans ((firstTestsAgree ρ hsmall).trans hshort))

private def nextExtra : Tm :=
  .rop .sll cache (.rop .add (.var 22) (.rop .mul (.lit (-1)) pending))
private def nextBitTest (t : Tm) : Tm := .br .beq (.rop .and (.lit 1) t) (.lit 0)
private def nextShort : Tm := nextBitTest payload
private def nextLong : Tm := nextBitTest (.rop .or (masked32 nextExtra) (masked32 payload))
private def widthNine : Tm :=
  .br .beq (.rop .add (.rop .and (.var 22) (.lit 0xffffffff)) (.lit 0xfffffffffffffff7)) (.lit 0)

private def widthCheck (width : Word) : Bool :=
  evalBr .beq (evalR .add (evalR .and width 0xffffffff) 0xfffffffffffffff7) 0

private theorem widthMask_W (ρ : Env) :
    (Tm.rop .and (.var 22) (.lit 0xffffffff)).W ρ = evalR .and (ρ.w 22) 0xffffffff :=
  Tm.W_rop ρ .and (.var 22) (.lit 0xffffffff)

private theorem widthDifference_W (ρ : Env) :
    (Tm.rop .add (.rop .and (.var 22) (.lit 0xffffffff)) (.lit 0xfffffffffffffff7)).W ρ =
      evalR .add (evalR .and (ρ.w 22) 0xffffffff) 0xfffffffffffffff7 :=
  (Tm.W_rop ρ .add _ _).trans (congrArg (fun x => evalR .add x 0xfffffffffffffff7) (widthMask_W ρ))

private theorem widthNine_B (ρ : Env) : widthNine.B ρ = widthCheck (ρ.w 22) :=
  (Tm.B_br ρ .beq _ _).trans (congrArg (fun x => evalBr .beq x 0) (widthDifference_W ρ))

private theorem nextShiftAmountNonzero (n width : Word)
    (h : (8 : Word).ult n = false) (hw : widthCheck width = true) :
    (width + (-1 : Word) * n &&& 63) ≠ 0 := by
  simp only [widthCheck, evalBr, evalR] at hw
  have hn : (-1 : Word) * n = -n := (BitVec.neg_eq_neg_one_mul n).symm
  rw [hn]
  bv_decide

private theorem lowNextShift (data width n : Word) (h : (8 : Word).ult n = false)
    (hw : widthCheck width = true) :
    1 &&& evalR .sll data (evalR .add width (evalR .mul (-1) n)) = 0 := by
  simp only [evalR, GoalBv.sll_amt]
  exact lowShiftZero _ _ (nextShiftAmountNonzero n width h hw)

private theorem nextExtra_W (ρ : Env) :
    nextExtra.W ρ = evalR .sll (cache.W ρ) (evalR .add (ρ.w 22) (evalR .mul (-1) (pending.W ρ))) := by
  simp only [nextExtra, Tm.W_rop, Tm.W_var, Tm.W_lit]

private theorem nextExtraLowZero (ρ : Env) (h : small.B ρ = false) (hw : widthNine.B ρ = true) :
    1 &&& nextExtra.W ρ = 0 :=
  (congrArg (fun x : Word => 1 &&& x) (nextExtra_W ρ)).trans
    (lowNextShift (cache.W ρ) (ρ.w 22) (pending.W ρ) h ((widthNine_B ρ).symm.trans hw))

private theorem nextBitTestCongr (ρ : Env) (t u : Tm)
    (equalLow : (1 : Word) &&& t.W ρ = 1 &&& u.W ρ) :
    (nextBitTest t).B ρ = (nextBitTest u).B ρ :=
  brLeftCongr ρ .beq _ _ (.lit 0) equalLow

private theorem nextTestsAgree (ρ : Env) (h : small.B ρ = false) (hw : widthNine.B ρ = true) :
    nextLong.B ρ = nextShort.B ρ := by
  apply nextBitTestCongr
  simp only [masked32, Tm.W_rop, Tm.W_lit, evalR]
  exact lowMerge _ _ (nextExtraLowZero ρ h hw)

theorem nalNextZero : HandGoal [(nextShort, false), (nextLong, true), (widthNine, true), (small, false)] := by
  intro ρ h
  have hshort := h (nextShort, false) (List.mem_cons_self ..)
  have hlong := h (nextLong, true) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hwidth := h (widthNine, true) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hsmall := h (small, false)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  exact Bool.false_ne_true (hshort.symm.trans ((nextTestsAgree ρ hsmall hwidth).symm.trans hlong))

theorem nalNextOne : HandGoal [(nextShort, true), (nextLong, false), (widthNine, true), (small, false)] := by
  intro ρ h
  have hshort := h (nextShort, true) (List.mem_cons_self ..)
  have hlong := h (nextLong, false) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hwidth := h (widthNine, true) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hsmall := h (small, false)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  exact Bool.false_ne_true (hlong.symm.trans ((nextTestsAgree ρ hsmall hwidth).trans hshort))
