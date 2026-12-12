import NoCompiler.Deployment.Linux.AArch64.Replacement
import NoCompiler.Deployment.Replacement.InPlace.L2
import Tests.Rel.ReplaceMainA64
open NoCompiler.Deployment.Binding NoCompiler.Deployment.ELF
open NoCompiler.ISA.RV64.Rel

/-!
AArch64 in-place whole-program replacement between two separately loaded Linux ELFs.
The two images are built from `examples/equivalence/a64/replace_main_{l,r}.s` with
`clang --target=aarch64-linux-gnu -c` and
`ld.lld -m aarch64elf -z max-page-size=4096 --no-relax -e main -T examples/deployment/layout-main-a64.ld`.
The changed word is the first instruction of `bump`; both versions tail-call `helper`.
-/
namespace Tests.Rel.L4MainA64
open NoCompiler Machine Core Deployment Rel NoCompiler.Rel.Replacement NoCompiler.ISA.AArch64.Rel.Replacement.Context
open Tests.Rel.ReplaceMainA64

set_option maxRecDepth 100000
set_option maxHeartbeats 300000

def bytes (b : Bool) : ByteArray :=
  if b then elf_file "repo:examples/deployment/a64-main_r.elf" else elf_file "repo:examples/deployment/a64-main_l.elf"

def image (b : Bool) : Elf :=
  (parseElfWith NoCompiler.Deployment.Linux.AArch64.pageRules NoCompiler.Deployment.Linux.AArch64.machine (bytes b)).getD ⟨ByteArray.empty, NoCompiler.Deployment.Linux.AArch64.pageRules, 0, 0, 0, 0, []⟩

theorem parses (b : Bool) : parseElfWith NoCompiler.Deployment.Linux.AArch64.pageRules NoCompiler.Deployment.Linux.AArch64.machine (bytes b) = some (image b) := by
  cases b <;> exact NoCompiler.Deployment.Replacement.InPlace.eq_some_getD (by decide +kernel)

theorem parsedOnTarget (b : Bool) : (image b).ParsedFor NoCompiler.Deployment.Linux.AArch64.pageRules NoCompiler.Deployment.Linux.AArch64.machine := by
  have raw : (image b).bytes = bytes b := by cases b <;> rfl
  unfold Elf.ParsedFor
  rw [raw]
  exact parses b

def sampleInput : NoCompiler.Deployment.Linux.RV64.Input := ⟨[[112]], [], 42⟩

def samplePolicy : NoCompiler.Deployment.Linux.RV64.Policy := ⟨128, 0x1000⟩

def sampleLayout : NoCompiler.Deployment.Linux.RV64.Layout :=
  let layout : NoCompiler.Deployment.Linux.RV64.Layout := ⟨0x700000, 0x701000, 0x700100, 0x700400, 0x700380, [],
    fun _ => 0, []⟩
  { layout with auxiliary := NoCompiler.Deployment.Linux.RV64.requiredAux (image false) layout }

theorem sampleLegal (b : Bool) (machineState : Arm64.State) :
    (NoCompiler.Deployment.Linux.AArch64.target samplePolicy (image b)).legal sampleInput ⟨sampleLayout, machineState⟩ := by
  refine ⟨parsedOnTarget b, ?_⟩
  change NoCompiler.Deployment.Linux.RV64.Legal samplePolicy (image b) sampleInput sampleLayout
  clear machineState
  constructor
  all_goals first
    | (solve | decide +kernel | cases b <;> decide +kernel)
    | intro seg member
      have checked : (image b).segments.all (fun s =>
          decide (s.pageEnd (image b).page ≤ sampleLayout.stackLo ∨
            sampleLayout.stackHi ≤ s.pageStart (image b).page)) = true := by
        cases b <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp checked seg member)
    | intro pair required
      have auxiliary : NoCompiler.Deployment.Linux.RV64.requiredAux (image b) sampleLayout = sampleLayout.auxiliary := by
        cases b <;> decide +kernel
      exact auxiliary ▸ required
    | simp [sampleInput]

theorem binding (b : Bool) : codeCheck (image b) (code b) = true := by
  cases b <;> decide +kernel

theorem same : (image false).sameOutside (image true) 0x210130 0x210134 = true := by decide +kernel

example : (image false).sameOutside (image true) 0x210134 0x210138 = false := by decide +kernel

private theorem entryAddress (b : Bool) : (image b).entry = 0x210120 := by
  cases b <;> decide +kernel

private theorem zeroOutside : ¬ D.mem 0 := by decide +kernel

def certificate : NoCompiler.Deployment.Linux.AArch64.ReplacementCertificate (bytes false) (bytes true) where
  imageL := image false
  imageR := image true
  parsesL := parses false
  parsesR := parses true
  codeL := code false
  codeR := code true
  domL := D
  domR := D
  entry := 0x210120
  lo := 0x210130
  hi := 0x210134
  sig := (main true).sig
  total := by decide
  programL := program false
  programR := program true
  checkedL := prog false
  checkedR := prog true
  registeredL := by decide +kernel
  registeredR := by decide +kernel
  args := mainArgs
  observes := Obs
  bindingL := binding false
  bindingR := binding true
  same := same
  entryAddress := entryAddress false
  zeroOutsideL := zeroOutside
  zeroOutsideR := zeroOutside
  replace := replaceSafe

/-- From their distinct checked Linux handoffs, the ELF candidate is safe, fault free and total
    and every final outcome is matched by the original. -/
theorem l4 (T : Typed.TokEnv) {inL inR : NoCompiler.Deployment.Linux.RV64.Input} {l r : NoCompiler.Deployment.Linux.AArch64.Choice} {policy : NoCompiler.Deployment.Linux.RV64.Policy}
    (coupled : NoCompiler.Deployment.Linux.AArch64.CoupledA64 inL inR l r) (aux : l.auxiliary = r.auxiliary)
    (legalL : (NoCompiler.Deployment.Linux.AArch64.target policy (image false)).legal inL l)
    (legalR : (NoCompiler.Deployment.Linux.AArch64.target policy (image true)).legal inR r) :
    let s := NoCompiler.Deployment.Linux.AArch64.initial (image false) inL l
    let t := NoCompiler.Deployment.Linux.AArch64.initial (image true) inR r
    (code false).LoadedA s.mem ∧ (code true).LoadedA t.mem ∧
    TotalRefine (NoCompiler.ISA.AArch64.Step (code false) top) (NoCompiler.ISA.AArch64.Step (code true) top)
      (NoCompiler.ISA.AArch64.InD D) (NoCompiler.ISA.AArch64.InD D) Obs s t ∧
    NoCompiler.Rel.Replacement.Safe.SafeS (NoCompiler.ISA.AArch64.Step (code true) top)
      (NoCompiler.ISA.AArch64.Step (code true) ((NoCompiler.ISA.AArch64.Typed.Sig.spec (main true).sig T).perm mainArgs t)) (NoCompiler.ISA.AArch64.InD D) t ∧
    NoCompiler.Rel.Replacement.Safe.FaultFreeS (NoCompiler.ISA.AArch64.Step (code true) top) (NoCompiler.ISA.AArch64.InD D) t ∧
    Core.Exec (NoCompiler.ISA.AArch64.Step (code true) top) (NoCompiler.ISA.AArch64.InD D)
      ((NoCompiler.ISA.AArch64.Typed.Sig.spec (main true).sig T).Done mainArgs t) t :=
  certificate.sound T coupled aux legalL legalR

/-- With a contract-respecting syscall handler, the candidate ELF is memory-safe and
    every hardware execution terminates with the checked postcondition. -/
theorem candidateHw (T : Typed.TokEnv) (input : NoCompiler.Deployment.Linux.RV64.Input) (choice : NoCompiler.Deployment.Linux.AArch64.Choice)
    {policy : NoCompiler.Deployment.Linux.RV64.Policy} (legal : (NoCompiler.Deployment.Linux.AArch64.target policy (image true)).legal input choice)
    {svc : Arm64.State → Arm64.State} (handler : NoCompiler.ISA.AArch64.Adequacy.HandlerOk svc) :
    let s := NoCompiler.Deployment.Linux.AArch64.initial (image true) input choice
    let spec := NoCompiler.ISA.AArch64.Typed.Sig.spec (main true).sig T
    (∀ t, NoCompiler.ISA.AArch64.HwRun svc D s t → NoCompiler.ISA.AArch64.InD D t →
      (∃ t', NoCompiler.ISA.AArch64.HwStep svc t t') ∧
      ∀ t', NoCompiler.ISA.AArch64.HwStep svc t t' → NoCompiler.ISA.AArch64.Step (code true) (spec.perm mainArgs s) t t') ∧
    (∀ t, NoCompiler.ISA.AArch64.HwRun svc D s t → ¬ NoCompiler.ISA.AArch64.InD D t → spec.Done mainArgs s t) ∧
    ¬ ∃ f : Nat → Arm64.State, f 0 = s ∧ ∀ n, NoCompiler.ISA.AArch64.InD D (f n) ∧ NoCompiler.ISA.AArch64.HwStep svc (f n) (f (n + 1)) := by
  let s := NoCompiler.Deployment.Linux.AArch64.initial (image true) input choice
  have limits := noFootprint (σ := (main true).sig) rfl rfl T mainArgs s (code true)
  exact certificate.hardware T input choice legal handler (mainPre true T s) limits.1 limits.2

#print axioms l4
#print axioms candidateHw

end Tests.Rel.L4MainA64
