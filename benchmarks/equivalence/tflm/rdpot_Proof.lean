import NoCompiler.ISA.RV64.Rel.BvEquiv
import Std.Tactic.BVDecide
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

namespace RoundingDivideByPOT
open NoCompiler NoCompiler.Rel

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def entry : Word := 0x11120

def baseline : Code := ⟨entry, #[
  0xfff00613#32, 0x00b61633#32, 0xfff64693#32, 0x40c57633#32,
  0x4016d69b#32, 0x01f5571b#32, 0x0006061b#32, 0x00e686b3#32,
  0x40b5553b#32, 0x00c6a5b3#32, 0x00b5053b#32, 0x00008067#32]⟩

def widened : Code := ⟨entry, #[
  0x00100613#32, 0x000526b3#32, 0x00b61633#32, 0x00158593#32,
  0x40d60633#32, 0x20c52533#32, 0x40b55533#32, 0x00008067#32]⟩

def rotate : Code := ⟨entry, #[
  0x43f55613#32, 0x00c50633#32, 0x60b656b3#32, 0x40b65533#32,
  0x03f6d693#32, 0x00d50533#32, 0x00008067#32]⟩

def dom (code : Code) : Dom := [(entry, 4 * code.words.size)]

private def explored (code : Code) :=
  Bv.exploreOut code (dom code) entry code.words.size [Reg.a0]

private def output (code : Code) : Tm :=
  (((explored code).getD []).headD ([], [])).1.headD (.lit 0)

private def baselineValue (x e : Word) : Word :=
  let power := evalR .sll 1 e
  let threshold := evalShW .srliw x 31 + evalShW .sraiw (power + (-1)) 1
  let remainder := evalRW .addw (evalR .andn x ((-1) * power)) 0
  evalRW .addw (evalRW .sraw x e + bool64 (threshold.slt remainder)) 0

private def widenedValue (x e : Word) : Word :=
  evalR .sra (2 * x + evalR .sll 1 e + (-1) * bool64 (x.slt 0)) (e + 1)

private def rotateValue (x e : Word) : Word :=
  let y := x + evalSh .srai x 63
  evalR .sra y e + evalSh .srli (evalR .ror y e) 63

private theorem baselineResult (ρ : Env) :
    (output baseline).W ρ = baselineValue (ρ.w 10) (ρ.w 11) := rfl

private theorem widenedResult (ρ : Env) :
    (output widened).W ρ = widenedValue (ρ.w 10) (ρ.w 11) := rfl

private theorem rotateResult (ρ : Env) :
    (output rotate).W ρ = rotateValue (ρ.w 10) (ρ.w 11) := rfl

private theorem valuesEqual (x e : Word) (hx : x = sext32 x) (he : e.toNat < 32) :
    baselineValue x e = widenedValue x e ∧ baselineValue x e = rotateValue x e := by
  have he32 : (e.setWidth 32).toNat % 32 = e.toNat := by
    simp only [BitVec.toNat_setWidth]
    omega
  have he64 : e.toNat % 64 = e.toNat := by omega
  have nextNat : (e + (1 : Word)).toNat = e.toNat + 1 := by
    rw [BitVec.toNat_add]
    change (e.toNat + 1) % (2^64) = e.toNat + 1
    omega
  have next64 : (e + (1 : Word)).toNat % 64 = (e + 1).toNat := by omega
  have back : 64 - e.toNat = ((64 : Word) - e).toNat := by
    rw [BitVec.toNat_sub]
    change 64 - e.toNat = (2^64 - e.toNat + 64) % (2^64)
    omega
  have inRange : e.ult 32 = true := decide_eq_true he
  simp only [baselineValue, widenedValue, rotateValue, evalR, evalRW, evalSh, evalShW, w32, bool64]
  simp only [he32, he64, next64, BitVec.rotateRight_def, back]
  unfold sext32 at hx
  clear he he32 he64 nextNat next64 back
  constructor <;> bv_decide

/-- The RV64 representation of the source contract. -/
def pre (s : State) : Prop :=
  s.reg Reg.a0 = sext32 (s.reg Reg.a0) ∧ (s.reg Reg.a1).toNat < 32

private theorem equivalent (right : Code)
    (hExplore : explored right = some [([output right], [])])
    (hResult : ∀ s, pre s → (output baseline).W (entryEnv s) =
                             (output right).W (entryEnv s)) :
    PartialEquiv baseline (dom baseline) entry right (dom right) entry pre ⟨[Reg.a0], 0⟩ := by
  have hBaseline : explored baseline = some [([output baseline], [])] := rfl
  apply Bv.bv_equiv hBaseline hExplore
  intro s h left hl right' hr _ _
  obtain rfl := List.mem_singleton.mp hl
  obtain rfl := List.mem_singleton.mp hr
  exact congrArg (fun v => [v]) (hResult s h)

theorem widened_equiv :
    PartialEquiv baseline (dom baseline) entry widened (dom widened) entry pre ⟨[Reg.a0], 0⟩ := by
  apply equivalent widened rfl
  intro s h
  rw [baselineResult, widenedResult]
  exact (valuesEqual _ _ h.1 h.2).1

theorem rotate_equiv :
    PartialEquiv baseline (dom baseline) entry rotate (dom rotate) entry pre ⟨[Reg.a0], 0⟩ := by
  apply equivalent rotate rfl
  intro s h
  rw [baselineResult, rotateResult]
  exact (valuesEqual _ _ h.1 h.2).2

#print axioms widened_equiv
#print axioms rotate_equiv

end RoundingDivideByPOT
