import Person.Conv.Guard.ImageCode
open NoCompiler.ISA.RV64.Rel

/-! # The guard's run at the image's addresses, every pointer aligned: it exists -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Person.Conv.Guard.ImageAlignedRun
open Person.Conv.Guard.ImageCode
open NoCompiler NoCompiler.Rel

theorem runs_AlI : runsWith (decArithWith (refutesT runAlI.table runAlI.search)) codeI DI eI runAlI =
    true := by native_decide

end Person.Conv.Guard.ImageAlignedRun
