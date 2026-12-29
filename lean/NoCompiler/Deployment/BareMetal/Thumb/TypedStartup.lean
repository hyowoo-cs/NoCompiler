import NoCompiler.Deployment.BareMetal.Thumb.Flash
import NoCompiler.Deployment.BareMetal.Thumb.BootPrefix
import NoCompiler.ISA.Thumb.Typed.Checker.Soundness
open NoCompiler.ISA.Thumb NoCompiler.ISA.Thumb.Typed

namespace NoCompiler.Deployment.BareMetal.Thumb.Flash
open NoCompiler.Deployment.BareMetal.Thumb.Flash

open NoCompiler.ISA.Thumb NoCompiler.ISA.Thumb.Typed

/-- Check the reset prefix and the closed typed program on the same ELF code
image. The application precondition is evaluated on the state reached by
the prefix, after its initialization writes and real BL. -/
theorem check_after_boot {prof : Profile} {board : Board} {img : NoCompiler.Deployment.ELF.Image.Image}
    {bytes : ByteArray} {seed out : NoCompiler.ISA.Thumb.State} {prefixDom body : Dom32}
    {c : NoCompiler.ISA.Thumb.Code} {base fuel : Nat} {perm : Perm32} {fs : List Fn}
    {callee : Addr32} {sig : Typed.Sig} {T : TokEnv32} {args : Logic.Val} {F : TokFp32}
    (legal : (target board img).legal bytes seed)
    (bound : NoCompiler.Deployment.Binding.thumbBind img base c = true) (address : c.base = BitVec.ofNat 32 base)
    (boot : NoCompiler.Deployment.BareMetal.Thumb.BootPrefix.run prof c perm prefixDom fuel (initial board img seed) = some out)
    (bootProtected : NoCompiler.ISA.Thumb.Protected c perm)
    (checked : NoCompiler.ISA.Thumb.Typed.Prog.check prof c [] fs = true)
    (registered : (NoCompiler.ISA.Thumb.Typed.Prog.lib [] fs).lookup callee = some (sig, body))
    (total : sig.isPartial = false)
    (entry : NoCompiler.ISA.Thumb.Entry body callee out) (pre : NoCompiler.ISA.Thumb.Typed.Sig32.Pre sig T args F out)
    (bodyProtected : NoCompiler.ISA.Thumb.Protected c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec sig T).perm (args, F) out)) :
    NoCompiler.ISA.Thumb.HwRun prof prefixDom (initial board img seed) out ∧
    c.Loaded out.mem ∧
    NoCompiler.ISA.Thumb.Exec prof c ((NoCompiler.ISA.Thumb.Typed.Sig32.spec sig T).perm (args, F) out) body
      ((NoCompiler.ISA.Thumb.Typed.Sig32.spec sig T).Done (args, F) out) out := by
  have initialLoaded := loaded (layout_of_check legal.2) bound address (seed := seed)
  obtain ⟨bootRun, outLoaded⟩ := (NoCompiler.Deployment.BareMetal.Thumb.BootPrefix.sound boot).2 bootProtected initialLoaded
  have verified := Prog.meets_of_mem (T := T) (fun _ _ _ h => by cases h) checked registered
  exact ⟨bootRun, outLoaded, (verified.total total).meets _ _ entry pre bodyProtected⟩

end NoCompiler.Deployment.BareMetal.Thumb.Flash
