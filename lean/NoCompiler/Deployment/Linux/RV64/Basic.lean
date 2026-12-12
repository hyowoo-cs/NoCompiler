import NoCompiler.Deployment.Linux.RV64.Handoff
import NoCompiler.Deployment.Binding.RV64Pages
open NoCompiler.Deployment.Binding NoCompiler.Deployment.ELF
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.Linux.RV64
open NoCompiler.Deployment.Linux.RV64

def machine : Nat := 243

/-- Page geometry for the supported 4 KiB, 48-bit native target profile. -/
def pageRules : PageRules := linux4K

structure Choice extends NoCompiler.Deployment.Linux.RV64.Layout where
  registers : Reg → Word

def initial (elf : Elf) (input : NoCompiler.Deployment.Linux.RV64.Input) (choice : Choice) : State :=
  { regs := NoCompiler.ISA.RV64.State.upd choice.registers Reg.sp choice.sp
    pc := elf.entry
    mem := NoCompiler.Deployment.Linux.RV64.memory elf input choice.toLayout
    trace := []
    exit := none }

def target (policy : NoCompiler.Deployment.Linux.RV64.Policy) (elf : Elf) : Target NoCompiler.Deployment.Linux.RV64.Input Choice State :=
  ⟨fun a w => elf.ParsedFor pageRules machine ∧ NoCompiler.Deployment.Linux.RV64.Legal policy elf a w.toLayout, initial elf⟩

/-- Obligations on a Linux handoff projected into the RV64 machine state. -/
def ProjectedHandoff (policy : NoCompiler.Deployment.Linux.RV64.Policy) (elf : Elf) (input : NoCompiler.Deployment.Linux.RV64.Input) (s : State) : Prop :=
  elf.ParsedFor pageRules machine ∧ s.pc = elf.entry ∧ s.trace = [] ∧ s.exit = none ∧
    ∃ layout, NoCompiler.Deployment.Linux.RV64.Legal policy elf input layout ∧ s.regs Reg.sp = layout.sp ∧
      NoCompiler.Deployment.Linux.RV64.LoadedBytes elf input layout s.mem

theorem representsHandoffs (policy : NoCompiler.Deployment.Linux.RV64.Policy) (elf : Elf) :
    (target policy elf).RepresentsHandoffs (ProjectedHandoff policy elf) := by
  rintro input s ⟨parsed, pc, trace, exit, layout, legal, sp, bytes⟩
  refine ⟨⟨layout,s.regs⟩, ⟨parsed,legal⟩, ?_⟩
  have regs : NoCompiler.ISA.RV64.State.upd s.regs Reg.sp layout.sp = s.regs := by
    funext r
    by_cases hr : r = Reg.sp
    · simp [NoCompiler.ISA.RV64.State.upd, hr, sp]
    · simp [NoCompiler.ISA.RV64.State.upd, hr]
  have mem := bytes.eq_memory
  cases s
  simp_all [target, initial]

theorem initial_sp (elf : Elf) (input : NoCompiler.Deployment.Linux.RV64.Input) (choice : Choice) :
    (initial elf input choice).reg Reg.sp = choice.sp := rfl

theorem stack_ra_arbitrary (elf : Elf) (input : NoCompiler.Deployment.Linux.RV64.Input) (choice : Choice) :
    (initial elf input choice).reg Reg.ra = choice.registers Reg.ra := rfl

def pages (elf : Elf) (w : Choice) : NoCompiler.Deployment.Binding.RV64.Pages :=
  ⟨fun a => NoCompiler.Deployment.Linux.RV64.pageRead elf w.toLayout a = true,
   fun a => NoCompiler.Deployment.Linux.RV64.pageWrite elf w.toLayout a = true,
   fun a => NoCompiler.Deployment.Linux.RV64.pageExec elf w.toLayout a = true,
   fun a write exec => by simp [NoCompiler.Deployment.Linux.RV64.pageWrite,exec] at write⟩

theorem ready {policy : NoCompiler.Deployment.Linux.RV64.Policy} {elf : Elf} {c : Code} {grant : NoCompiler.Deployment.Linux.RV64.Input → State → Perm}
    (parsed : elf.ParsedFor pageRules machine) (ok : codeCheck elf c = true)
    (fits : ∀ a w, NoCompiler.Deployment.Linux.RV64.Legal policy elf a w.toLayout →
      NoCompiler.Deployment.Linux.RV64.GrantFits elf w.toLayout (grant a (initial elf a w))) :
    elf.ParsedFor pageRules machine ∧ NoCompiler.Deployment.Binding.RV64.Ready (target policy elf) c (fun _ => pages elf) grant := by
  refine ⟨parsed, ?_⟩
  refine ⟨codeCheck_aligned ok,?_,?_,fun a w h => ⟨fun _ rd => (fits a w h.2).pageReadable rd,
    fun _ wr => (fits a w h.2).pageWritable wr⟩⟩
  · intro a w _
    exact codeCheck_loaded ok (NoCompiler.Deployment.Linux.RV64.initialBacking a w.toLayout)
  · intro a w _ addr inCode
    have good := codeCheck_exec ok inCode
    simp only [Elf.execByte,Bool.and_eq_true] at good
    simp [pages, NoCompiler.Deployment.Linux.RV64.pageExec, good.1]

end NoCompiler.Deployment.Linux.RV64
