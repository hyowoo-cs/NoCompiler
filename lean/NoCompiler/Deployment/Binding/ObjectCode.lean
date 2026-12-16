import NoCompiler.Deployment.Binding.Relocatable
import NoCompiler.Deployment.Binding.AArch64
import NoCompiler.Deployment.Binding.RV64C
import NoCompiler.Deployment.Binding.ThumbObject

/-! Connect raw relocatable sections to each ISA's existing code-image binding. -/
namespace NoCompiler.Deployment.Binding.ObjectCode

open NoCompiler NoCompiler.Machine

theorem rv64Loaded {sec : Relocatable.Section} {offset placement : Nat}
    {code : Code} {mem : Word → Byte}
    (checked : Relocatable.check sec offset (rvBytes offset code).bytes = true)
    (placed : Relocatable.Holds sec placement mem)
    (base : code.base = BitVec.ofNat 64 (placement + offset)) :
    code.Loaded mem :=
  rvBytes_loaded (Relocatable.inMem checked placed) base

theorem rv64cLoaded {sec : Relocatable.Section} {offset placement : Nat}
    {code : NoCompiler.ISA.RV64.Mixed.Image} {mem : Word → Byte}
    (checked : Relocatable.check sec offset (rvcBytes offset code).bytes = true)
    (placed : Relocatable.Holds sec placement mem)
    (base : code.base = BitVec.ofNat 64 (placement + offset)) :
    ∀ i (hi : i < code.bytes.size), mem (code.base + BitVec.ofNat 64 i) = code.bytes[i] :=
  fun _ hi => rvcBytes_loaded (Relocatable.inMem checked placed) base hi

theorem aarch64Loaded {sec : Relocatable.Section} {offset placement : Nat}
    {code : Code} {mem : Arm64.Memory}
    (checked : Relocatable.check sec offset (rvBytes offset code).bytes = true)
    (placed : Relocatable.Holds sec placement (NoCompiler.ISA.AArch64.Rel.view mem))
    (execute : ExecMem (rvBytes offset code) placement mem)
    (align : aligned code.base 4)
    (base : code.base = BitVec.ofNat 64 (placement + offset)) :
    code.LoadedA mem :=
  a64Bytes_loaded (Relocatable.inMem checked placed) execute align base

end NoCompiler.Deployment.Binding.ObjectCode
