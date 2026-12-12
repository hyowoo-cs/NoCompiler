import Person.Conv.FastPath.Left.VisitCheck
import Person.Conv.FastPath.LoadDecision
import NoCompiler.Rel.Symbolic.Arithmetic.WExact
open NoCompiler.ISA.RV64.Rel
/-! L's loop check (`hckL_w`) by part: the exploration once, then each obligation. -/
namespace Person.Internal.LeftLoopObligations
open Person.Conv.FastPath.Left.VisitCheck
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder Person.Conv.FastPath.Reorder.LevelDecision
abbrev dL := Person.Conv.FastPath.LoadDecision.decS (decAug tabL (decWx decFast)) (decAug tabL (decWx decV))
def runsL := Person.Conv.FastPath.Left.VisitCheck.SL.runs NoCompiler.ISA.RV64.Rel.Lowered.isa dL Person.Conv.Code.cLc Person.Generated.HotPatch.Elf.Drc
def endsL : List (Rel.Side × Path × List JRec) := runsL.getD []
def headsL := endsL.filter (fun o => o.1.pc == some Person.Conv.FastPath.Left.VisitCheck.SL.h)
def exitsL := endsL.filter (fun o => o.1.pc == some Person.Conv.FastPath.Left.VisitCheck.SL.exit)
def thL (o : Rel.Side × Path × List JRec) := pin Person.Conv.FastPath.Left.VisitCheck.SL.C [] o.1 o.1
def muL (o : Rel.Side × Path × List JRec) := Person.Conv.FastPath.Left.VisitCheck.SL.C.memories o.1 o.1
end Person.Internal.LeftLoopObligations
