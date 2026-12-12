import NoCompiler.Deployment.Binding.Target
import NoCompiler.ISA.AArch64.Model.Adequacy
open NoCompiler.ISA.AArch64

namespace NoCompiler.Deployment.Binding.AArch64
open NoCompiler.Deployment.Binding
open NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed

structure Ready {I W : Type} (target : Target I W Arm64.State) (code : Code)
    (grant : I → Arm64.State → Perm) : Prop where
  loaded : ∀ a w, target.legal a w → code.LoadedA (target.initial a w).mem
  mapped : ∀ a w, target.legal a w → Mapped (grant a (target.initial a w)) (target.initial a w).mem
  protectedCode : ∀ a w, target.legal a w → Protected code (grant a (target.initial a w))

end NoCompiler.Deployment.Binding.AArch64
