import NoCompiler.Deployment.Linux.Common.Effects
import NoCompiler.Deployment.Linux.RV64.ReturningSyscall
import NoCompiler.Deployment.Linux.RV64.Sys
open NoCompiler.Deployment.Replacement.InPlace.RV64
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! A stateful boundary for projecting Linux process outcomes into the mixed
RV64 machine. The return-effect order follows LPS `Run.v:apply_effect`
at f1006fe8178338a499b5e5c41be83006c4edd058. The adapter keeps the model
state across steps and represents model decline separately from exit and
fault. The syscall relation supplies the outcomes. -/
namespace NoCompiler.Deployment.Linux.RV64
open NoCompiler.Rel
open NoCompiler

def returnState (s : State) (e : Effects) (events : List Event) : State :=
  { (s.sysRet e.result).setMem (e.apply s.mem) with trace := s.trace ++ events }

theorem returnState_trace (s : State) (e : Effects) (events : List Event) :
    (returnState s e events).trace = s.trace ++ events := rfl

theorem returnState_effect (s : State) (e : Effects) :
    ReturnEffect e.touches s (returnState s e []) := by
  refine ⟨⟨e.result, ?_⟩, fun _ outside => e.frame s.mem outside⟩
  simp only [returnState, List.append_nil]
  rfl

inductive Outcome (OS : Type) where
  | returned (next : OS) (effects : Effects) (events : List Event)
  | exited (next : OS) (status : Word) (events : List Event)
  | unsupported (number : Word)
  | fault

structure Config (OS : Type) where
  cpu : NoCompiler.ISA.RV64.Mixed.State
  os : OS

inductive Result (OS : Type) where
  | next (config : Config OS)
  | unsupported (number : Word)
  | fault

def applyOutcome {OS : Type} (c : Config OS) : Outcome OS → Result OS
  | .returned os effects events =>
    .next ⟨{ c.cpu with integer := returnState c.cpu.integer effects events }, os⟩
  | .exited os status events =>
    .next ⟨{ c.cpu with integer :=
      { c.cpu.integer.halt status with trace := c.cpu.integer.trace ++ events ++ [.exit status] } }, os⟩
  | .unsupported n => .unsupported n
  | .fault => .fault

/-- Permissions and executable byte checks come from the adapter's model
state. Syscalls receive the pre-call CPU and model state. -/
inductive Step {OS : Type} (img : NoCompiler.ISA.RV64.Mixed.Image) (perm : OS → Perm)
    (canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop)
    (syscall : OS → State → Outcome OS → Prop) : Config OS → Result OS → Prop
  | hardware {c : Config OS} {cpu : NoCompiler.ISA.RV64.Mixed.State} {raw op}
      (fetch : img.fetch c.cpu.integer.pc = some raw)
      (executable : canFetch c.os c.cpu.integer.pc raw.1)
      (decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op)
      (supported : ∀ encoding, op ≠ .unmodeled encoding)
      (step : NoCompiler.ISA.RV64.Mixed.Step img (perm c.os) c.cpu cpu) :
      Step img perm canFetch syscall c (.next ⟨cpu, c.os⟩)
  | syscall {c : Config OS} {out}
      (fetch : img.fetch c.cpu.integer.pc = some (.ordinary, 0x00000073))
      (executable : canFetch c.os c.cpu.integer.pc .ordinary)
      (live : c.cpu.integer.exit = none)
      (allowed : syscall c.os c.cpu.integer out) :
      Step img perm canFetch syscall c (applyOutcome c out)

def Next {OS : Type} (machine : Config OS → Result OS → Prop) (c d : Config OS) : Prop :=
  machine c (.next d)

/-- The existing mixed hardware proofs can consume a permission-checked
process step at any ordinary instruction. The OS state is unchanged. -/
theorem hardware_projection {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {canFetch : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → Outcome OS → Prop} {c d : Config OS}
    (ordinary : img.fetch c.cpu.integer.pc ≠ some (.ordinary, 0x00000073))
    (step : Next (Step img perm canFetch syscall) c d) :
    NoCompiler.ISA.RV64.Mixed.Step img Perm.top c.cpu d.cpu ∧ d.os = c.os := by
  unfold Next at step
  generalize resultEq : Result.next d = out at step
  cases step with
  | hardware _ _ _ _ hw =>
    cases resultEq
    exact ⟨hw.mono (Machine.Perm.le_top _), rfl⟩
  | syscall fetch _ _ _ => exact (ordinary fetch).elim

/-- Coverage quantifies over every reachable live configuration and prohibits
both an explicit model decline and vacuous coverage by a missing step. -/
def Covered {OS : Type} (machine : Config OS → Result OS → Prop) (initial : Config OS) : Prop :=
  ∀ c, Core.Steps (Next machine) (fun s => s.cpu.integer.exit = none) initial c →
    c.cpu.integer.exit = none →
      (∃ out, machine c out) ∧ ∀ n, ¬ machine c (.unsupported n)

/-- Model coverage and absence of program faults are separate obligations. -/
def FaultFree {OS : Type} (machine : Config OS → Result OS → Prop) (initial : Config OS) : Prop :=
  ∀ c, Core.Steps (Next machine) (fun s => s.cpu.integer.exit = none) initial c →
    ¬ machine c .fault

#print axioms returnState_effect
#print axioms hardware_projection
end NoCompiler.Deployment.Linux.RV64
