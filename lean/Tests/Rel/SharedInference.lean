import NoCompiler.ISA.AArch64.Rel.Infer
import NoCompiler.ISA.Armv7EM.Rel.Infer
import NoCompiler.ISA.RV64.Rel.Certificate.Infer

namespace Tests.Rel.SharedInference
open NoCompiler NoCompiler.Rel

-- Keep each ISA's exclusions and the signed ARM candidates.
def regs : List Tm := [0, 2, 3, 12, 13, 29, 30, 31].map Tm.var
#guard ISA.RV64.Rel.entryVars regs == [3, 12, 13, 29, 30, 31].map Tm.var
#guard ISA.AArch64.Rel.entryVars regs == [0, 2, 3, 12, 13, 29].map Tm.var
#guard ISA.Armv7EM.Rel.entryVars regs == [0, 2, 3, 12].map Tm.var
#guard (ISA.RV64.Rel.candFacts [32] [] []).length == 1
#guard (ISA.AArch64.Rel.candFacts [32] [] []).length == 2
#guard (ISA.Armv7EM.Rel.candFacts [32] [] []).length == 2

def base : Cert := { outs := [0], zone := 0, pre := [.blit true] }
def seed : Cert := { base with cuts := [
  { pcL := 4, pcR := 8, facts := [.blit true, .blit false], uniL := [.blit true] }] }

def arrivals (_ : Cert) : List InferBase.Arrival := [(0, entrySide 4, entrySide 8, [], [])]
#guard (InferBase.houdini arrivals seed 0).cuts.map (·.facts) == [[.blit true, .blit false]]
#guard (InferBase.houdini arrivals seed 8).cuts.map (·.facts) == [[.blit true]]
#guard (InferBase.minimize seed (fun _ => true) false).cuts.map (·.uniL) == [[.blit true]]
#guard (InferBase.minimize seed (fun _ => true) true).cuts.map (·.uniL) == [[]]

-- An oracle hit cannot replace the final check. A failed minimization falls back
-- to the original candidate, and unaligned choices do not consume the solve budget.
def trial (check : Cert → Bool) :=
  InferBase.search base
    (List.replicate 24 ([(1, 2)], (1, 1)) ++ [([(4, 8)], (2, 1))])
    id (fun X => X.cuts.any (·.pcL == 4)) id (fun _ => true) check
    (fun X => { X with pre := [] }) id

#guard !(trial (fun _ => false)).2
#guard (trial (fun X => !X.pre.isEmpty)).2
#guard (trial (fun X => !X.pre.isEmpty)).1.pre == base.pre
#guard (trial (fun _ => true)).1.cuts.map (·.kL) == [2]

end Tests.Rel.SharedInference
