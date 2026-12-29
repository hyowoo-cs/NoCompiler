import NoCompiler.ISA.RV64.Typed.Api
import NoCompiler.ISA.AArch64.Typed.Api
import NoCompiler.ISA.Thumb.Typed.Api

/-! The public names of `ISA.<target>.Typed` (Guarantees.lean, Api.lean): the checker aliases
    resolve, and a checked function's guarantee projects to each named property. -/
open NoCompiler

section RV64
open ISA.RV64.Typed

example (f : ISA.RV64.Typed.Fn) (c : Code) (T : Typed.TokEnv) (h : f.check c = true)
    (hnc : f.callees = []) (hp : f.sig.isPartial = false) :
    Terminates c [(f.entry, 4 * f.size)] f.entry T f.sig ∧
      MemorySafe c [(f.entry, 4 * f.size)] f.entry T f.sig ∧
      FramePreserved c [(f.entry, 4 * f.size)] f.entry T f.sig ∧
      MeetsPartial c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  have hm : MeetsTotal c [(f.entry, 4 * f.size)] f.entry T f.sig :=
    ISA.RV64.Typed.Fn.check_sound_leaf f c T h hnc hp
  ⟨hm.terminates, hm.memorySafe, hm.framePreserved, hm.toPartial⟩

example (f : ISA.RV64.Typed.Fn) (c : Code) (T : Typed.TokEnv) (h : f.check c = true)
    (hnc : f.callees = []) :
    MemorySafe c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  MeetsPartial.memorySafe (ISA.RV64.Typed.Fn.check_soundP_leaf f c T h hnc)

end RV64

section AArch64
open ISA.AArch64.Typed

example (f : NoCompiler.ISA.AArch64.Typed.Fn) (c : Code) (T : Typed.TokEnv) (h : f.check c = true)
    (hn : f.callees = []) (hp : f.sig.isPartial = false) :
    Terminates c [(f.entry, 4 * f.size)] f.entry T f.sig ∧
      MemorySafe c [(f.entry, 4 * f.size)] f.entry T f.sig ∧
      FramePreserved c [(f.entry, 4 * f.size)] f.entry T f.sig ∧
      NoCompiler.ISA.AArch64.Typed.Meets c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  have hm : MeetsTotal c [(f.entry, 4 * f.size)] f.entry T f.sig :=
    ISA.AArch64.Typed.Fn.check_soundF f c T h hn hp
  ⟨hm.terminates, hm.memorySafe, hm.framePreserved, hm.meets⟩

end AArch64

section Thumb
open ISA.Thumb.Typed

example (prof : NoCompiler.ISA.Thumb.Profile) (f : NoCompiler.ISA.Thumb.Typed.Fn) (c : NoCompiler.ISA.Thumb.Code) (T : NoCompiler.ISA.Thumb.Typed.TokEnv32)
    (h : f.check prof c = true) (hn : f.callees = []) (hp : f.sig.isPartial = false) :
    Terminates prof c [(f.entry, f.byteSize)] f.entry T f.sig ∧
      MemorySafe prof c [(f.entry, f.byteSize)] f.entry T f.sig ∧
      FramePreserved prof c [(f.entry, f.byteSize)] f.entry T f.sig :=
  have hm : MeetsTotal prof c [(f.entry, f.byteSize)] f.entry T f.sig :=
    ISA.Thumb.Typed.Fn.check_soundF f c T h hn hp
  ⟨hm.terminates, hm.memorySafe, hm.framePreserved⟩

end Thumb
