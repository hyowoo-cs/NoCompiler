import NoCompiler.ISA.Thumb.Typed.Guarantees
import NoCompiler.ISA.Thumb.Typed.Exit
import NoCompiler.ISA.Thumb.Typed.Interface
import NoCompiler.ISA.Thumb.Typed.Checker.Soundness

/-!
The ARMv7E-M typed checker API: `Fn`, `Fn.check`, `Prog.check`, and their soundness theorems,
all in `NoCompiler.ISA.Thumb.Typed`. `check_soundIn`/`check_soundF` conclude `MeetsTotal`
(= `MeetsF`).
-/
