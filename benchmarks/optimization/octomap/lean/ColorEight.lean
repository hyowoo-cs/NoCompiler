import NoCompiler.Rel.Symbolic.HandGoal
open NoCompiler NoCompiler.Rel
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

private def pack (r g b : Word) : Word :=
  (0xff#64 &&& r) ||| (0xffffff00#64 &&&
    ((0xffff00ff#64 &&& (0x10000#64 * b)) ||| (0x100#64 * (0xff#64 &&& g))))

private theorem eightWords (r g b n : Word)
    (bad : (pack (w32 rvDivu r n) (w32 rvDivu g n) (w32 rvDivu b n) +
      0xffffffffffffffff#64 * pack (r >>> 3) (g >>> 3) ((b &&& 0xffffffff#64) >>> 3) == 0#64) = false)
    (count : ((n &&& 0xffffffff#64) + 0xfffffffffffffff8#64 == 0#64) = true) : False := by
  have hc : n.setWidth 32 = 8#32 := by clear bad; bv_decide
  unfold pack w32 at bad
  rw [hc] at bad
  simp only [rvDivu] at bad
  simp (config := { decide := true }) only [ite_false] at bad
  bv_decide

private theorem refute (i j : Tm) (step : ∀ ρ : Env, i.B ρ = false → j.B ρ = true → False) :
    HandGoal [(i,false),(j,true)] := by
  intro ρ h
  exact step ρ (h _ (.head _)) (h _ (.tail _ (.head _)))

private def packed (r g b : Tm) : Tm :=
  .rop .or (.rop .and (.lit 0xff#64) r)
    (.rop .and (.lit 0xffffff00#64)
      (.rop .or (.rop .and (.lit 0xffff00ff#64) (.rop .mul (.lit 0x10000#64) b))
        (.rop .mul (.lit 0x100#64) (.rop .and (.lit 0xff#64) g))))

private theorem packedW (ρ : Env) (r g b : Tm) :
    (packed r g b).W ρ = pack (r.W ρ) (g.W ρ) (b.W ρ) := by
  simp only [packed, pack, Tm.W_rop, Tm.W_lit, evalR]

private def diff (x y : Tm) : Tm :=
  .br .beq (.rop .add x (.rop .mul (.lit 0xffffffffffffffff#64) y)) (.lit 0#64)
private def guard8 (n : Tm) : Tm :=
  .br .beq (.rop .add (.rop .and n (.lit 0xffffffff#64)) (.lit 0xfffffffffffffff8#64)) (.lit 0#64)
private def divided (r g b n : Tm) : Tm :=
  packed (.rwop .divuw r n) (.rwop .divuw g n) (.rwop .divuw b n)
private def shifted (r g b : Tm) : Tm :=
  packed (.sh .srli r 3) (.sh .srli g 3) (.sh .srli (.rop .and b (.lit 0xffffffff#64)) 3)

private theorem difference (ρ : Env) (x y : Tm) :
    (diff x y).B ρ = (x.W ρ + 0xffffffffffffffff#64 * y.W ρ == 0#64) := by
  simp only [diff, Tm.B_br, Tm.W_rop, Tm.W_lit, evalBr, evalR]

private theorem check8 (ρ : Env) (n : Tm) :
    (guard8 n).B ρ = ((n.W ρ &&& 0xffffffff#64) + 0xfffffffffffffff8#64 == 0#64) := by
  have lift (m k z : Word) :
      (Tm.br .beq (.rop .add (.rop .and n (.lit m)) (.lit k)) (.lit z)).B ρ =
        ((n.W ρ &&& m) + k == z) := by
    simp only [Tm.B_br, Tm.W_rop, Tm.W_lit, evalBr, evalR]
  exact lift 0xffffffff#64 0xfffffffffffffff8#64 0#64

private theorem allEight (r g b n : Tm) :
    HandGoal [(diff (divided r g b n) (shifted r g b),false),(guard8 n,true)] := by
  apply refute
  intro ρ bad count
  simp only [difference, divided, shifted, packedW, check8, Tm.W_rwop, Tm.W_sh, Tm.W_rop,
    Tm.W_lit, evalRW, evalR, evalSh] at bad count
  exact eightWords (r.W ρ) (g.W ρ) (b.W ρ) (n.W ρ) bad count
-- The guard fixes the low 32 bits of the count. The sums remain arbitrary.
theorem eight : HandGoal [(diff (divided (.var 212) (.var 213) (.var 214) (.var 215))
    (shifted (.var 212) (.var 213) (.var 214)), false), (guard8 (.var 215), true)] := by
  exact allEight (.var 212) (.var 213) (.var 214) (.var 215)
