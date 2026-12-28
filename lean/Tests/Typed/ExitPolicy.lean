import NoCompiler.ISA.RV64.Typed.Api
import NoCompiler.ISA.AArch64.Typed.Api
import NoCompiler.ISA.Thumb.Typed.Api

/-! The exit policy (`Typed.ExitPolicy`, `ISA.<target>.Typed.Ends`): a checked function meets its
    signature under `mayExit` on all three ISAs, and Thumb also under `returns`. -/
open NoCompiler
open NoCompiler.Typed (ExitPolicy)

example : (ExitPolicy.returns ≤ ExitPolicy.mayExit) ∧ ¬ (ExitPolicy.mayExit ≤ ExitPolicy.returns) :=
  ⟨ExitPolicy.le_mayExit _, fun h => h trivial⟩

example (f : ISA.RV64.Typed.Fn) (c : Code) (T : Typed.TokEnv) (h : f.check c = true)
    (hnc : f.callees = []) (hp : f.sig.isPartial = false) :
    ISA.RV64.Typed.MeetsTotalWith c [(f.entry, 4 * f.size)] f.entry T f.sig .mayExit :=
  ISA.RV64.Typed.MeetsTotal.ends (ISA.RV64.Typed.Fn.check_sound_leaf f c T h hnc hp)

example (f : NoCompiler.ISA.AArch64.Typed.Fn) (c : Code) (T : Typed.TokEnv) (h : f.check c = true)
    (hn : f.callees = []) (hp : f.sig.isPartial = false) :
    ISA.AArch64.Typed.MeetsTotalWith c [(f.entry, 4 * f.size)] f.entry T f.sig .mayExit :=
  ISA.AArch64.Typed.MeetsTotal.ends (ISA.AArch64.Typed.Fn.check_soundF f c T h hn hp)

example (prof : NoCompiler.ISA.Thumb.Profile) (f : NoCompiler.ISA.Thumb.Typed.Fn) (c : NoCompiler.ISA.Thumb.Code) (T : NoCompiler.ISA.Thumb.Typed.TokEnv32)
    (h : f.check prof c = true) (hn : f.callees = []) (hp : f.sig.isPartial = false) :
    ISA.Thumb.Typed.MeetsTotalWith prof c [(f.entry, f.byteSize)] f.entry T f.sig .returns ∧
      ISA.Thumb.Typed.MeetsTotalWith prof c [(f.entry, f.byteSize)] f.entry T f.sig .mayExit :=
  have hm := ISA.Thumb.Typed.Fn.check_soundF f c T h hn hp
  ⟨ISA.Thumb.Typed.MeetsTotal.returns hm, ISA.Thumb.Typed.MeetsTotal.ends hm⟩
