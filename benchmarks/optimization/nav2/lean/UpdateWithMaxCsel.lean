import NoCompiler.Rel.Symbolic.HandGoal
set_option maxRecDepth 1000
set_option maxHeartbeats 1000000
open NoCompiler NoCompiler.Rel

-- The cell cut uses v203 for the current index and M2 for memory.
private def idx : Tm := .rop .and (.var 203) (.lit 0xffffffff#64)
private def dst : Tm := .rop .add (.var 19) idx
private def src : Tm :=
  .rop .add idx (.ld .ld (.mvar 2) (.rop .add (.var 20) (.lit 0x110#64)))
private def byteAt (a : Tm) : Tm := .ld .lbu (.mvar 2) a
private def unchanged (x : Tm) : Tm :=
  .br .beq (.rop .add (.rop .and (.lit 0xff#64) x)
    (.rop .mul (.lit 0xffffffffffffffff#64) x)) (.lit 0#64)

-- The unconditional store writes either the original byte or the layer byte.

private theorem byteOk (a : Tm) : HandGoal [(unchanged (byteAt a), false)] := by
  intro ρ h
  have bad := h _ (.head _)
  clear h
  change ((255#64 &&& loadVal .lbu (ρ.m 2) (a.W ρ)) +
    0xffffffffffffffff#64 * loadVal .lbu (ρ.m 2) (a.W ρ) == 0#64) = false at bad
  rw [GoalBv.loadVal_lbu] at bad
  bv_decide

theorem masterByte : HandGoal [(unchanged (byteAt dst), false)] := byteOk dst
theorem layerByte : HandGoal [(unchanged (byteAt src), false)] := byteOk src

private theorem mask (m : Mem) (addr : Word) : 0xffffffff#64 &&& loadVal .lbu m addr = loadVal .lbu m addr := by
  have z := GoalBv.loadVal_lbu m addr
  have h (x : BitVec 8) : 0xffffffff#64 &&& x.setWidth 64 = x.setWidth 64 := by bv_decide
  exact (congrArg (fun x => 0xffffffff#64 &&& x) z).trans ((h _).trans z.symm)

-- The same conditional comparison occurs in the original branch and in csel.
-- Masking a zero-extended byte to 32 bits preserves the comparison.
private def wins (x y : Tm) : Tm :=
  .ite (.bnot (.br .beq (.rop .add x (.lit 0xffffffffffffff01#64)) (.lit 0#64)))
    (.br .bltu x y) (.blit true)
private def low (x : Tm) : Tm := .rop .and (.lit 0xffffffff#64) x
private def branch (x y : Tm) : Tm :=
  .br .beq (.rop .add (.b2w (wins x y)) (.lit 0xffffffffffffffff#64)) (.lit 0#64)
private def selectFlag (x y : Tm) : Tm :=
  .br .beq (.b2w (wins (low x) (low y))) (.lit 1#64)

private theorem addEq (ρ : Env) (x x' z : Tm) (h : x.W ρ = x'.W ρ) :
    (Tm.rop .add x z).W ρ = (Tm.rop .add x' z).W ρ := by
  rw [Tm.W_rop, Tm.W_rop, h]

private theorem cmpEq (ρ : Env) (op : BrOp) (x y x' y' : Tm)
    (h : x.W ρ = x'.W ρ) (k : y.W ρ = y'.W ρ) :
    (Tm.br op x y).B ρ = (Tm.br op x' y').B ρ := by
  rw [Tm.B_br, Tm.B_br, h, k]

private theorem iteEq (ρ : Env) (x y x' y' : Tm)
    (h : x.B ρ = x'.B ρ) (k : y.B ρ = y'.B ρ) :
    (Tm.ite (.bnot x) y (.blit true)).B ρ =
    (Tm.ite (.bnot x') y' (.blit true)).B ρ := by
  have it (e f g : Tm) : (Tm.ite e f g).B ρ = (bif e.B ρ then f.B ρ else g.B ρ) := by
    unfold Tm.B
    show (if (e.eval ρ).B = true then f.eval ρ else g.eval ρ).B = _
    cases (e.eval ρ).B <;> rfl
  simp only [it,Tm.B_bnot,h,k]

private theorem winEq (ρ : Env) (x y x' y' : Tm)
    (h : x.W ρ = x'.W ρ) (k : y.W ρ = y'.W ρ) :
    (wins x y).B ρ = (wins x' y').B ρ :=
  iteEq ρ _ _ _ _ (cmpEq ρ .beq _ (.lit 0#64) _ (.lit 0#64)
    (addEq ρ x x' (.lit 0xffffffffffffff01#64) h) rfl)
    (cmpEq ρ .bltu x y x' y' h k)

private theorem flagEq (ρ : Env) (x y : Tm) (h : x.B ρ = y.B ρ) :
    (Tm.br .beq (.rop .add (.b2w x) (.lit 0xffffffffffffffff#64)) (.lit 0#64)).B ρ =
    (Tm.br .beq (.b2w y) (.lit 1#64)).B ρ := by
  have aux (u v : Bool) (e : u = v) : evalBr .beq (evalR .add (bool64 u) 0xffffffffffffffff#64) 0#64 = evalBr .beq (bool64 v) 1#64 := by subst v; cases u <;> rfl
  have lift (c d e : Word)
      (p : evalBr .beq (evalR .add (bool64 (x.B ρ)) c) d = evalBr .beq (bool64 (y.B ρ)) e) :
      (Tm.br .beq (.rop .add (.b2w x) (.lit c)) (.lit d)).B ρ =
      (Tm.br .beq (.b2w y) (.lit e)).B ρ := by
    simp only [Tm.B_br, Tm.W_rop, Tm.W_b2w, Tm.W_lit]
    exact p
  exact lift _ _ _ (aux _ _ h)

private theorem agree (ρ : Env) (x y : Tm)
    (hx : (low x).W ρ = x.W ρ) (hy : (low y).W ρ = y.W ρ) :
    (branch x y).B ρ = (selectFlag x y).B ρ :=
  flagEq ρ (wins x y) (wins (low x) (low y)) (winEq ρ x y (low x) (low y) hx.symm hy.symm)

private theorem narrow (ρ : Env) (m a : Tm) :
    (low (.ld .lbu m a)).W ρ = (Tm.ld .lbu m a).W ρ := by
  exact mask (m.M ρ) (a.W ρ)

private theorem conflict (ρ : Env) (m x y : Tm) (u v : Bool)
    (h : (branch (.ld .lbu m x) (.ld .lbu m y)).B ρ = u)
    (k : (selectFlag (.ld .lbu m x) (.ld .lbu m y)).B ρ = v) : u = v :=
  h.symm.trans ((agree ρ _ _ (narrow ρ m x) (narrow ρ m y)).trans k)

private theorem cell (m x y : Tm) (u v : Bool) (hne : u ≠ v) :
    HandGoal [(branch (.ld .lbu m x) (.ld .lbu m y), u),
              (selectFlag (.ld .lbu m x) (.ld .lbu m y), v)] := by
  have lift (i j : Tm) (same : ∀ ρ : Env, i.B ρ = u → j.B ρ = v → u = v) : HandGoal [(i,u),(j,v)] := by
    intro ρ h
    exact hne (same ρ (h _ (.head _)) (h _ (.tail _ (.head _))))
  exact lift _ _ (fun ρ => conflict ρ m x y u v)

private def flags (u v : Bool) :=
  [(branch (byteAt dst) (byteAt src), u), (selectFlag (byteAt dst) (byteAt src), v)]

theorem skip : HandGoal (flags true false) := cell (.mvar 2) dst src true false (by decide)
theorem store : HandGoal (flags false true) := cell (.mvar 2) dst src false true (by decide)
