import NoCompiler.Deployment.Replacement.InPlace.L2
import Lean
import NoCompiler.Rel.Symbolic.HandGoal
import NoCompiler.ISA.AArch64.Rel.Infer
import NoCompiler.ISA.AArch64.Rel.Hand
import NoCompiler.ISA.AArch64.Rel.SigPre
import NoCompiler.ISA.AArch64.Rel.DagRun
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness
import NoCompiler.Tactic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace RelGoalProof0
open NoCompiler NoCompiler.Rel
/-!
# OctoMap `getAverageChildColor` v5: the one goal the path checker leaves open

`nocompiler equiv prove orig/getAverageChildColor.s candidates/getAverageChildColor_v5.s --target aarch64
--infer rust --cert certs/getAverageChildColor_v5.cert` decides every condition of the original-vs-
candidate check but one (`goals.lem`, `goal_1`): at the return of the candidate's fast path (its guard:
the count c, low 32 bits, is at most 8 and not 0, and the sums r, g, b are below 8192) the returned words
are equal. The original packs `r / c`, `g / c`, `b / c` (three `udiv`); the candidate packs
`(x * m) >> 16` with `m = (c + 65535) / c`.

Proof: the guard gives c in 1..8; in each case the divisors are constants and `bv_decide` checks the
two words equal for every r, g, b below 8192.
-/
open NoCompiler NoCompiler.Rel
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem colour_div : HandGoal [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xff#64) (.rwop NoCompiler.RWOp.divuw (.var 224) (.var 227))) (.rop NoCompiler.ROp.and (.lit 0xffffff00#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff00ff#64) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rwop NoCompiler.RWOp.divuw (.var 226) (.var 227)))) (.rop NoCompiler.ROp.mul (.lit 0x100#64) (.rop NoCompiler.ROp.and (.lit 0xff#64) (.rwop NoCompiler.RWOp.divuw (.var 225) (.var 227)))))))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.mul (.var 224) (.rwop NoCompiler.RWOp.divuw (.rop NoCompiler.ROp.add (.var 227) (.lit 0xffff#64)) (.var 227))) 16)) (.rop NoCompiler.ROp.and (.lit 0xffffff00#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff00ff#64) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.mul (.var 226) (.rwop NoCompiler.RWOp.divuw (.rop NoCompiler.ROp.add (.var 227) (.lit 0xffff#64)) (.var 227)))) 16))) (.rop NoCompiler.ROp.mul (.lit 0x100#64) (.rop NoCompiler.ROp.and (.lit 0xff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.mul (.var 225) (.rwop NoCompiler.RWOp.divuw (.rop NoCompiler.ROp.add (.var 227) (.lit 0xffff#64)) (.var 227))) 16))))))))) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.and (.var 227) (.lit 0xffffffff#64)) (.lit 0x0#64)), false), ((.br NoCompiler.BrOp.beq (.b2w (.ite (.bnot (.br NoCompiler.BrOp.bltu (.lit 0x8#64) (.rop NoCompiler.ROp.and (.var 227) (.lit 0xffffffff#64)))) (.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.var 226) (.lit 0xffffffff#64)) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.var 224) (.lit 0xffffffff#64)) (.rop NoCompiler.ROp.and (.var 225) (.lit 0xffffffff#64)))))) 13)) (.lit 0x0#64)) (.blit false))) (.lit 0x1#64)), true)] := by
  goal_unfold
  obtain ⟨h1, h2, h3⟩ := h
  -- the guard: c (low 32 bits) is 1..8, r, g, b (low 32 bits) below 8192
  have hg : (!(8#64).ult (ρ.w 227 &&& 4294967295#64)) = true ∧
      (4294967295#64 &&& (4294967295#64 &&& (ρ.w 226 &&& 4294967295#64 ||| 4294967295#64 &&&
        (ρ.w 224 &&& 4294967295#64 ||| ρ.w 225 &&& 4294967295#64))) >>> 13 == 0#64) = true := by
    by_cases hc : (!(8#64).ult (ρ.w 227 &&& 4294967295#64)) = true
    · simp only [hc, ↓reduceIte, V.B_b] at h3
      refine ⟨hc, ?_⟩
      revert h3; split <;> simp_all
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, V.B_b] at h3
      simp at h3
  obtain ⟨hc8, hx⟩ := hg
  have hm : BitVec.setWidth 32 (ρ.w 227 + 65535#64) = BitVec.setWidth 32 (ρ.w 227) + 65535#32 := by bv_decide
  rw [hm] at h1
  have hk : BitVec.setWidth 32 (ρ.w 227) = 1#32 ∨ BitVec.setWidth 32 (ρ.w 227) = 2#32 ∨ BitVec.setWidth 32 (ρ.w 227) = 3#32 ∨
      BitVec.setWidth 32 (ρ.w 227) = 4#32 ∨ BitVec.setWidth 32 (ρ.w 227) = 5#32 ∨ BitVec.setWidth 32 (ρ.w 227) = 6#32 ∨
      BitVec.setWidth 32 (ρ.w 227) = 7#32 ∨ BitVec.setWidth 32 (ρ.w 227) = 8#32 := by bv_decide
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk <;>
  · rw [hk] at h1
    simp only [rvDivu, BitVec.reduceAdd] at h1
    simp (config := { decide := true }) only [ite_false] at h1
    bv_decide

end RelGoalProof0

namespace RelCheck
open NoCompiler NoCompiler.Rel

def codeL : Code := ⟨0x6b310#64, #[0xf940000c#32, 0xb40010ec#32, 0xf940018a#32, 0xb400016a#32, 0x39403149#32, 0x39403548#32, 0x7103fd3f#32, 0x540001a1#32, 0x7103fd1f#32, 0x54000161#32, 0x3940394a#32, 0x7103fd5f#32, 0x54000121#32, 0x2a1f03ea#32, 0x2a1f03eb#32, 0x2a1f03e8#32, 0x2a1f03e9#32, 0xf940058f#32, 0xb50000cf#32, 0x14000014#32, 0x3940394a#32, 0x5280002b#32, 0xf940058f#32, 0xb400020f#32, 0x394031ee#32, 0x394035ed#32, 0x7103fddf#32, 0x540000e1#32, 0x7103fdbf#32, 0x540000a1#32, 0x394039ef#32, 0x7103fdff#32, 0x54000061#32, 0x14000006#32, 0x394039ef#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf940098f#32, 0xb400020f#32, 0x394031ee#32, 0x394035ed#32, 0x7103fddf#32, 0x540000e1#32, 0x7103fdbf#32, 0x540000a1#32, 0x394039ef#32, 0x7103fdff#32, 0x54000061#32, 0x14000006#32, 0x394039ef#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf9400d8f#32, 0xb400020f#32, 0x394031ee#32, 0x394035ed#32, 0x7103fddf#32, 0x540000e1#32, 0x7103fdbf#32, 0x540000a1#32, 0x394039ef#32, 0x7103fdff#32, 0x54000061#32, 0x14000006#32, 0x394039ef#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf940118f#32, 0xb400020f#32, 0x394031ee#32, 0x394035ed#32, 0x7103fddf#32, 0x540000e1#32, 0x7103fdbf#32, 0x540000a1#32, 0x394039ef#32, 0x7103fdff#32, 0x54000061#32, 0x14000006#32, 0x394039ef#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf940158f#32, 0xb400020f#32, 0x394031ee#32, 0x394035ed#32, 0x7103fddf#32, 0x540000e1#32, 0x7103fdbf#32, 0x540000a1#32, 0x394039ef#32, 0x7103fdff#32, 0x54000061#32, 0x14000006#32, 0x394039ef#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf940198f#32, 0xb400020f#32, 0x394031ee#32, 0x394035ed#32, 0x7103fddf#32, 0x540000e1#32, 0x7103fdbf#32, 0x540000a1#32, 0x394039ef#32, 0x7103fdff#32, 0x54000061#32, 0x14000006#32, 0x394039ef#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf9401d8e#32, 0xb400014e#32, 0x394031cd#32, 0x394035cc#32, 0x7103fdbf#32, 0x54000161#32, 0x7103fd9f#32, 0x54000121#32, 0x394039ce#32, 0x7103fddf#32, 0x540000e1#32, 0x3500014b#32, 0x52801fe8#32, 0x52801fec#32, 0x52801fe9#32, 0x14000009#32, 0x394039ce#32, 0x0b0d0129#32, 0x0b0c0108#32, 0x0b0e014a#32, 0x1100056b#32, 0x1acb0929#32, 0x1acb090c#32, 0x1acb0948#32, 0x53103d00#32, 0x33181d80#32, 0x33001d20#32, 0xd65f03c0#32]⟩
def DL : Dom := [(0x6b310, 608)]
def eL : Word := 0x6b310

def codeR : Code := ⟨0x6b310#64, #[0xf940000c#32, 0xb4000f4c#32, 0xf940018a#32, 0xb400016a#32, 0x39403149#32, 0x39403548#32, 0x3940394a#32, 0x7103fd3f#32, 0x54000181#32, 0x7103fd1f#32, 0x54000141#32, 0x7103fd5f#32, 0x54000101#32, 0x2a1f03ea#32, 0x2a1f03eb#32, 0x2a1f03e8#32, 0x2a1f03e9#32, 0xf940058f#32, 0xb50000af#32, 0x14000011#32, 0x5280002b#32, 0xf940058f#32, 0xb40001cf#32, 0x394031ee#32, 0x394035ed#32, 0x394039ef#32, 0x7103fddf#32, 0x540000a1#32, 0x7103fdbf#32, 0x54000061#32, 0x7103fdff#32, 0x540000a0#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf940098f#32, 0xb40001cf#32, 0x394031ee#32, 0x394035ed#32, 0x394039ef#32, 0x7103fddf#32, 0x540000a1#32, 0x7103fdbf#32, 0x54000061#32, 0x7103fdff#32, 0x540000a0#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf9400d8f#32, 0xb40001cf#32, 0x394031ee#32, 0x394035ed#32, 0x394039ef#32, 0x7103fddf#32, 0x540000a1#32, 0x7103fdbf#32, 0x54000061#32, 0x7103fdff#32, 0x540000a0#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf940118f#32, 0xb40001cf#32, 0x394031ee#32, 0x394035ed#32, 0x394039ef#32, 0x7103fddf#32, 0x540000a1#32, 0x7103fdbf#32, 0x54000061#32, 0x7103fdff#32, 0x540000a0#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf940158f#32, 0xb40001cf#32, 0x394031ee#32, 0x394035ed#32, 0x394039ef#32, 0x7103fddf#32, 0x540000a1#32, 0x7103fdbf#32, 0x54000061#32, 0x7103fdff#32, 0x540000a0#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf940198f#32, 0xb40001cf#32, 0x394031ee#32, 0x394035ed#32, 0x394039ef#32, 0x7103fddf#32, 0x540000a1#32, 0x7103fdbf#32, 0x54000061#32, 0x7103fdff#32, 0x540000a0#32, 0x0b0e0129#32, 0x0b0d0108#32, 0x0b0f014a#32, 0x1100056b#32, 0xf9401d8e#32, 0xb400014e#32, 0x394031cd#32, 0x394035cc#32, 0x394039ce#32, 0x7103fdbf#32, 0x54000101#32, 0x7103fd9f#32, 0x540000c1#32, 0x7103fddf#32, 0x54000081#32, 0x350000eb#32, 0x12bfe000#32, 0xd65f03c0#32, 0x0b0d0129#32, 0x0b0c0108#32, 0x0b0e014a#32, 0x1100056b#32, 0x2a08012d#32, 0x2a0a01ad#32, 0x530d7dad#32, 0x7100217f#32, 0x7a4099a0#32, 0x540001c1#32, 0x529fffee#32, 0x0b0b01ce#32, 0x1acb09ce#32, 0x1b0e7d29#32, 0x1b0e7d0c#32, 0x1b0e7d48#32, 0x53107d29#32, 0x53107d8c#32, 0x53107d08#32, 0x53103d00#32, 0x33181d80#32, 0x33001d20#32, 0xd65f03c0#32, 0x1acb0929#32, 0x1acb090c#32, 0x1acb0948#32, 0x17fffff9#32]⟩
def DR : Dom := [(0x6b310, 608)]
def eR : Word := 0x6b310


-- goals proved by hand (docs/implementation/relational-checker.md)
def hg_goal_1 : List (Tm × Bool) := [ ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xff#64) (.rwop NoCompiler.RWOp.divuw (.var 224) (.var 227))) (.rop NoCompiler.ROp.and (.lit 0xffffff00#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff00ff#64) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.rwop NoCompiler.RWOp.divuw (.var 226) (.var 227)))) (.rop NoCompiler.ROp.mul (.lit 0x100#64) (.rop NoCompiler.ROp.and (.lit 0xff#64) (.rwop NoCompiler.RWOp.divuw (.var 225) (.var 227)))))))) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.mul (.var 224) (.rwop NoCompiler.RWOp.divuw (.rop NoCompiler.ROp.add (.var 227) (.lit 0xffff#64)) (.var 227))) 16)) (.rop NoCompiler.ROp.and (.lit 0xffffff00#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.lit 0xffff00ff#64) (.rop NoCompiler.ROp.mul (.lit 0x10000#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.mul (.var 226) (.rwop NoCompiler.RWOp.divuw (.rop NoCompiler.ROp.add (.var 227) (.lit 0xffff#64)) (.var 227)))) 16))) (.rop NoCompiler.ROp.mul (.lit 0x100#64) (.rop NoCompiler.ROp.and (.lit 0xff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.mul (.var 225) (.rwop NoCompiler.RWOp.divuw (.rop NoCompiler.ROp.add (.var 227) (.lit 0xffff#64)) (.var 227))) 16))))))))) (.lit 0x0#64)) , false) , ((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.and (.var 227) (.lit 0xffffffff#64)) (.lit 0x0#64)) , false) , ((.br NoCompiler.BrOp.beq (.b2w (.ite (.bnot (.br NoCompiler.BrOp.bltu (.lit 0x8#64) (.rop NoCompiler.ROp.and (.var 227) (.lit 0xffffffff#64)))) (.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.sh NoCompiler.ShOp.srli (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.var 226) (.lit 0xffffffff#64)) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.or (.rop NoCompiler.ROp.and (.var 224) (.lit 0xffffffff#64)) (.rop NoCompiler.ROp.and (.var 225) (.lit 0xffffffff#64)))))) 13)) (.lit 0x0#64)) (.blit false))) (.lit 0x1#64)) , true) ]
theorem hg_goal_1_ok : HandGoal hg_goal_1 := @RelGoalProof0.colour_div
def hand : HandRefs := [hg_goal_1]
theorem hand_ok : HandOk hand := (HandOk.cons hg_goal_1_ok HandOk.nil)
set_option nocompiler.native true
@[irreducible] def cert : Cert := { outs := [0], zone := 0, fuel := 4096, search := true, table := [],   pre := [],   cuts := [{ pcL := 0x6b3ac#64, pcR := 0x6b3a0#64, kL := 1, kR := 1, vars := [200, 201, 202, 203], mem := 1, regsL := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 200)), (8, (.var 201)), (10, (.var 202)), (11, (.var 203)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       regsR := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 200)), (8, (.var 201)), (10, (.var 202)), (11, (.var 203)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       facts := [], slotsL := [], slotsR := [], baseR := false, baseC := false, retL := false, stepL := true, stepR := true, carry := [], uniL := [], uniR := [] }, { pcL := 0x6b3f0#64, pcR := 0x6b3dc#64, kL := 1, kR := 1, vars := [204, 205, 206, 207], mem := 2, regsL := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 204)), (8, (.var 205)), (10, (.var 206)), (11, (.var 207)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       regsR := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 204)), (8, (.var 205)), (10, (.var 206)), (11, (.var 207)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       facts := [], slotsL := [], slotsR := [], baseR := false, baseC := false, retL := false, stepL := true, stepR := true, carry := [], uniL := [], uniR := [] }, { pcL := 0x6b434#64, pcR := 0x6b418#64, kL := 1, kR := 1, vars := [208, 209, 210, 211], mem := 3, regsL := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 208)), (8, (.var 209)), (10, (.var 210)), (11, (.var 211)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       regsR := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 208)), (8, (.var 209)), (10, (.var 210)), (11, (.var 211)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       facts := [], slotsL := [], slotsR := [], baseR := false, baseC := false, retL := false, stepL := true, stepR := true, carry := [], uniL := [], uniR := [] }, { pcL := 0x6b478#64, pcR := 0x6b454#64, kL := 1, kR := 1, vars := [212, 213, 214, 215], mem := 4, regsL := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 212)), (8, (.var 213)), (10, (.var 214)), (11, (.var 215)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       regsR := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 212)), (8, (.var 213)), (10, (.var 214)), (11, (.var 215)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       facts := [], slotsL := [], slotsR := [], baseR := false, baseC := false, retL := false, stepL := true, stepR := true, carry := [], uniL := [], uniR := [] }, { pcL := 0x6b4bc#64, pcR := 0x6b490#64, kL := 1, kR := 1, vars := [216, 217, 218, 219], mem := 5, regsL := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 216)), (8, (.var 217)), (10, (.var 218)), (11, (.var 219)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       regsR := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 216)), (8, (.var 217)), (10, (.var 218)), (11, (.var 219)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       facts := [], slotsL := [], slotsR := [], baseR := false, baseC := false, retL := false, stepL := true, stepR := true, carry := [], uniL := [], uniR := [] }, { pcL := 0x6b500#64, pcR := 0x6b4cc#64, kL := 1, kR := 1, vars := [220, 221, 222, 223], mem := 6, regsL := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 220)), (8, (.var 221)), (10, (.var 222)), (11, (.var 223)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       regsR := [(12, (.ld NoCompiler.LdOp.ld (.mvar 0) (.var 0))), (9, (.var 220)), (8, (.var 221)), (10, (.var 222)), (11, (.var 223)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       facts := [], slotsL := [], slotsR := [], baseR := false, baseC := false, retL := false, stepL := true, stepR := true, carry := [], uniL := [], uniR := [] }, { pcL := 0x6b554#64, pcR := 0x6b514#64, kL := 1, kR := 1, vars := [224, 225, 226, 227], mem := 7, regsL := [(9, (.var 224)), (8, (.var 225)), (10, (.var 226)), (11, (.var 227)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       regsR := [(9, (.var 224)), (8, (.var 225)), (10, (.var 226)), (11, (.var 227)), (1, (.var 1)), (2, (.var 2)), (3, (.var 3)), (4, (.var 4)), (5, (.var 5)), (6, (.var 6)), (7, (.var 7)), (16, (.var 16)), (17, (.var 17)), (18, (.var 18)), (19, (.var 19)), (20, (.var 20)), (21, (.var 21)), (22, (.var 22)), (23, (.var 23)), (24, (.var 24)), (25, (.var 25)), (26, (.var 26)), (27, (.var 27)), (28, (.var 28)), (29, (.var 29)), (30, (.var 30)), (31, (.var 31))],       facts := [], slotsL := [], slotsR := [], baseR := false, baseC := false, retL := false, stepL := true, stepR := true, carry := [], uniL := [], uniR := [] }] }

theorem rel_ok : ISA.AArch64.Rel.checkH codeL DL eL codeR DR eR cert hand = true := by nocompiler_kernel
theorem partial_equiv : ISA.AArch64.Rel.PartialEquiv codeL DL eL codeR DR eR (ISA.AArch64.Rel.Pre cert)
    (ISA.AArch64.Rel.obsOf cert) := ISA.AArch64.Rel.checkH_sound rel_ok hand_ok


-- Level 2: the code images are what the ELF files deliver.
-- L: /home/ec2-user/work/octomap/build/liboctomap.so.2.0.1 (sha256 4ef6003de1e829abe54dbd98648779be4159d15582a804d917d708c6e69f6ae9)
def bytesL : ByteArray := elf_file "/home/ec2-user/work/octomap/build/liboctomap.so.2.0.1"
def imgL : NoCompiler.Deployment.ELF.Image.Image := (NoCompiler.Deployment.ELF.Image.parse bytesL).getD (NoCompiler.Deployment.ELF.Image.decode ByteArray.empty)
theorem parsedL : NoCompiler.Deployment.ELF.Image.parse bytesL = some imgL := NoCompiler.Deployment.Replacement.InPlace.parse_getD (by native_decide)
theorem boundL : NoCompiler.Deployment.Binding.rvBind imgL 0x6b310 codeL = true := by native_decide
-- R: /home/ec2-user/work/octomap/inplace-color/liboctomap.so.2.0.1 (sha256 0580e46cefa90db5c66b7ff48997c943244949afa391a28d228ba4bea18c47c6)
def bytesR : ByteArray := elf_file "/home/ec2-user/work/octomap/inplace-color/liboctomap.so.2.0.1"
def imgR : NoCompiler.Deployment.ELF.Image.Image := (NoCompiler.Deployment.ELF.Image.parse bytesR).getD (NoCompiler.Deployment.ELF.Image.decode ByteArray.empty)
theorem parsedR : NoCompiler.Deployment.ELF.Image.parse bytesR = some imgR := NoCompiler.Deployment.Replacement.InPlace.parse_getD (by native_decide)
theorem boundR : NoCompiler.Deployment.Binding.rvBind imgR 0x6b310 codeR = true := by native_decide

/-- The equivalence of the code the two ELF files deliver: each file parses, its code image is
    in any memory that holds the file's executable bytes at their link-time addresses, and the
    two code images are equivalent. -/
theorem deployed_equiv (mL mR : Arm64.Memory)
    (hL : NoCompiler.Deployment.Binding.Holds imgL 0 (ISA.AArch64.Rel.view mL)) (xL : NoCompiler.Deployment.Binding.HoldsExec imgL 0 mL)
    (hR : NoCompiler.Deployment.Binding.Holds imgR 0 (ISA.AArch64.Rel.view mR)) (xR : NoCompiler.Deployment.Binding.HoldsExec imgR 0 mR) :
    NoCompiler.Deployment.ELF.Image.parse bytesL = some imgL ∧ NoCompiler.Deployment.ELF.Image.parse bytesR = some imgR ∧
    codeL.LoadedA mL ∧ codeR.LoadedA mR ∧
    (ISA.AArch64.Rel.PartialEquiv codeL DL eL codeR DR eR (ISA.AArch64.Rel.Pre cert)
    (ISA.AArch64.Rel.obsOf cert)) :=
  ⟨parsedL, parsedR, NoCompiler.Deployment.Binding.a64Bind_loaded boundL hL xL (by decide), NoCompiler.Deployment.Binding.a64Bind_loaded boundR hR xR (by decide), partial_equiv⟩

/-- In place: outside [0x6b310, 0x6b570) the two files' images give the same byte and
    permissions at every link-time address, and they have the same ELF header and program
    headers. -/
theorem in_place : imgL.entry = imgR.entry ∧ imgL.phdrs = imgR.phdrs ∧
    ∀ a : Nat, NoCompiler.Deployment.Replacement.InPlace.inRegion 0x6b310 0x6b570 a = false →
      imgL.byte a = imgR.byte a ∧ imgL.readable a = imgR.readable a ∧
        imgL.writable a = imgR.writable a ∧ imgL.executable a = imgR.executable a :=
  NoCompiler.Deployment.ELF.Image.Image.sameOutside_sound (by native_decide)
#print axioms in_place

#print axioms deployed_equiv
end RelCheck


run_cmd do
  let name := `RelCheck.partial_equiv
  let .thmInfo _ ← Lean.getConstInfo name
    | throwError "expected a theorem: {name}"
  let axioms ← Lean.collectAxioms name
  let report := Lean.Json.mkObj [("theorem", Lean.toJson name.toString),
    ("axioms", Lean.toJson (axioms.map Lean.Name.toString))]
  IO.println ("NOCOMPILER_AXIOMS " ++ report.compress)
