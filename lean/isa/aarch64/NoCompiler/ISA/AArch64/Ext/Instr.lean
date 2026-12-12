import NoCompiler.ISA.AArch64.Ext.Dot
import NoCompiler.ISA.AArch64.Ext.MulElem

/-
nocompiler's AArch64 extension layer (docs/implementation/isa.md): the instructions it adds to
upstream's vendored ISA, one constructor per family, each family in its own file with its
syntax, decoder and execution. Today: dot product (`Ext/Dot.lean`) and integer vector multiply by
element (`Ext/MulElem.lean`). A later family (SVE, …)
adds a constructor here, a line in `decode` and a line in `exec`, and nothing else in this layer.

`A64/Machine.lean` tries `decode` only on words upstream's `Arm64.decode` leaves undecoded, so
an extension can only give a meaning to a word that had none. Part of the trusted base of an
AArch64 result.
-/
namespace NoCompiler.ISA.AArch64.Ext

/-- An instruction of the extension layer. -/
inductive Instr where
  | dot (i : NoCompiler.ISA.AArch64.Ext.Dot.Instr)
  | mulElem (i : NoCompiler.ISA.AArch64.Ext.MulElem.Instr)
  deriving DecidableEq, Repr

/-- The extension's decoder: the families in turn. Families decode disjoint encodings. -/
def decode (w : BitVec 32) : Option Instr :=
  match NoCompiler.ISA.AArch64.Ext.Dot.decode w with
  | some i => some (.dot i)
  | none => (NoCompiler.ISA.AArch64.Ext.MulElem.decode w).map .mulElem

/-- Execute an extension instruction. -/
def exec : Instr → Arm64.State → Arm64.State
  | .dot i, s => NoCompiler.ISA.AArch64.Ext.Dot.exec i s
  | .mulElem i, s => NoCompiler.ISA.AArch64.Ext.MulElem.exec i s

end NoCompiler.ISA.AArch64.Ext
