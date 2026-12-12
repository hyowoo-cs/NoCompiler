import Tests.Rel.SumTotal
import Tests.Rel.EntryZone
import NoCompiler.Tactic
open NoCompiler.ISA.RV64.Rel

/-!
`nocompiler_kernel` with `nocompiler.split`: the path check part by part
(Rel/Checker/Split.lean) proves the same `checkV … = true` as one kernel check. `SumTotal` has a
loop (a cut: the cut's segment is one part), `EntryZone` a stack zone. Standard axioms only.
-/

open NoCompiler NoCompiler.Rel

set_option nocompiler.split true in
theorem Tests.Rel.CheckSplit.sum_total :
    checkV Tests.Rel.SumTotal.codeL Tests.Rel.SumTotal.DL Tests.Rel.SumTotal.eL
      Tests.Rel.SumTotal.codeR Tests.Rel.SumTotal.DR Tests.Rel.SumTotal.eR Tests.Rel.SumTotal.cert =
      true := by
  nocompiler_kernel

set_option nocompiler.split true in
theorem Tests.Rel.CheckSplit.entry_zone :
    checkV Tests.Rel.EntryZone.codeL Tests.Rel.EntryZone.DL Tests.Rel.EntryZone.eL
      Tests.Rel.EntryZone.codeR Tests.Rel.EntryZone.DR Tests.Rel.EntryZone.eR Tests.Rel.EntryZone.cert =
      true := by
  nocompiler_kernel

#print axioms Tests.Rel.CheckSplit.sum_total
#print axioms Tests.Rel.CheckSplit.entry_zone
