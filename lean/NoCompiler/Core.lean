import NoCompiler.Machine.Abi
import NoCompiler.Core.CallProof
import NoCompiler.Core.Composition
import NoCompiler.Core.Driver
import NoCompiler.Core.Equiv
import NoCompiler.Core.Rank
import NoCompiler.Core.Reach
import NoCompiler.Core.Refine
import NoCompiler.Core.RunBlocks
import NoCompiler.Core.Noninterference
import NoCompiler.Core.RelCall
import NoCompiler.Core.RelComposition
import NoCompiler.Core.Point
import NoCompiler.Core.ObservableComposition
import NoCompiler.Core.RefineTrans
import NoCompiler.Core.ReplaySummary

/-!
`NoCompiler.Core`: the ISA-independent core: reachability, ranks, refinement, equivalence and
composition of runs (plain, observable, relational), call proofs and replay summaries over a
transition relation, and the point type the typed and relational checkers share. No machine
model. Entry module: imports every `NoCompiler/Core/` module.
-/
