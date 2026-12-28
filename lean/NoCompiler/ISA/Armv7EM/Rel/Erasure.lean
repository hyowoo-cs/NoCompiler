import NoCompiler.Core.Noninterference
import NoCompiler.ISA.Armv7EM.Model.Machine

/-! Terminal observations for handoffs without an ABI return. The byte predicate can
include the entire old stack. No assumption is made about unobserved memory. -/
namespace NoCompiler.ISA.Armv7EM.Erasure

structure Observation where
  reg : Reg4 → Prop
  byte : Addr32 → Prop

def Observation.Agree (o : Observation) (s t : State) : Prop :=
  s.pc = t.pc ∧ (∀ r, o.reg r → s.reg r = t.reg r) ∧
    ∀ a, o.byte a → s.mem a = t.mem a

/-- Both executions must reach their first exit without getting stuck. -/
def Noninterference (step : State → State → Prop) (inside : State → Prop)
    (related : State → State → Prop) (o : Observation) : Prop :=
  Core.Noninterference step inside related o.Agree

theorem of_post {step : State → State → Prop} {inside entry : State → Prop}
    {post related : State → State → Prop} {o : Observation}
    (run : ∀ s, entry s → Core.Exec step inside (post s) s)
    (valid : ∀ s t, related s t → entry s ∧ entry t)
    (agree : ∀ s t u v, related s t → post s u → post t v → o.Agree u v) :
    Noninterference step inside related o :=
  Core.Noninterference.of_post run valid agree

end NoCompiler.ISA.Armv7EM.Erasure
