import NoCompiler.Core
import NoCompiler.Logic
import NoCompiler.Machine
import NoCompiler.Typed
import NoCompiler.Rel
import NoCompiler.ISA.RV64
import NoCompiler.ISA.AArch64
import NoCompiler.ISA.Armv7EM
import NoCompiler.Deployment
import NoCompiler.Tactic
import NoCompiler.Crc

/-!
`NoCompiler`: the whole library, one entry module per layer (docs/architecture.md):
`Core`, `Logic`, `Machine`, `Typed`, `Rel`, the ISAs (`ISA.RV64`, `ISA.AArch64`, `ISA.Armv7EM`),
`Deployment`, `Tactic`, and `Crc`. Each imports every module of its layer.
-/
