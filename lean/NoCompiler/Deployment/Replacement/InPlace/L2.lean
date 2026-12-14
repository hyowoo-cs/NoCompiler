import Lean
import NoCompiler.Deployment.ELF.FilePath
import NoCompiler.Deployment.Binding.Linux
import NoCompiler.Deployment.Replacement.InPlace.Basic
import NoCompiler.Deployment.Replacement.InPlace.Image
import NoCompiler.Deployment.Replacement.OutOfPlace.Image
import NoCompiler.ISA.AArch64.Rel.Placed
open NoCompiler.Deployment.Binding NoCompiler.Deployment.ELF NoCompiler.Deployment.ELF.Image

/-!
# Level-2 (deployed ELF) statements for `nocompiler equiv prove`

`nocompiler equiv prove LEFT.elf:REGION RIGHT.elf:REGION` proves equivalence of the two code images the
relational checker reads (`codeL`, `codeR`: the `.text` of each file) and adds, in the same module,
that these images are what the ELF files deliver (docs/deployment.md):

* `elf_file "PATH"` embeds the file's bytes as a literal; the kernel checks everything about them
  (`parse`, `rvBind` by `decide +kernel`), the reader is not trusted. The tool records the file's
  SHA-256 next to the theorem.
* `ET_EXEC`: under the Linux loader model the code is loaded with no hypothesis
  (`rvLinux_loaded` / `a64Linux_loaded`).
* `ET_EXEC` or `ET_DYN`, any loader: `Holds img 0 m` is the hypothesis (statement-audit category
  `l2-relocation`): the image's executable bytes are at their link-time addresses, unchanged by
  relocation. A load base other than 0 is not covered (the code image has absolute addresses).
-/
namespace NoCompiler.Deployment.Replacement.InPlace

open Lean Elab Term

/-- The `n` bytes of the little-endian number `v` (byte `i` is `v / 256^i % 256`), split in halves
so that evaluation is `O(n log n)`. -/
def ofLE (n v : Nat) : ByteArray :=
  if h : n ≤ 64 then
    (List.range n).foldl (fun a i => a.push (v >>> (8 * i)).toUInt8) (ByteArray.emptyWithCapacity n)
  else
    let k := n / 2
    have : k < n := by omega
    have : n - k < n := by omega
    ofLE k (v % 2 ^ (8 * k)) ++ ofLE (n - k) (v >>> (8 * k))
termination_by n

/-- The little-endian number of `b[i:i+n]` (halves, as `ofLE`). -/
def leOf (b : ByteArray) (i n : Nat) : Nat :=
  if h : n ≤ 64 then
    (List.range n).foldr (fun j acc => acc * 256 + (b.get! (i + j)).toNat) 0
  else
    let k := n / 2
    have : k < n := by omega
    have : n - k < n := by omega
    leOf b i k + leOf b (i + k) (n - k) <<< (8 * k)
termination_by n

/-- Files above this size are embedded as one number (`ofLE`) rather than a byte-array literal, whose
elaboration takes memory per byte (an 8 MB shared library does not fit in 16 GB; a 200 KB Cortex-M
firmware already took more than 10 GB). -/
def elfFileLiteralMax : Nat := 1 <<< 16

/-- The bytes of an ELF file, read during elaboration (the kernel then checks the literal). The path
resolves as in `NoCompiler.Deployment.ELF.resolveFilePath` (absolute; `repo:PATH` from the repository
root; otherwise relative to the directory of the Lean file). Up to `elfFileLiteralMax` bytes: a
`ByteArray` literal; larger: `ofLE n v` with `v` one natural-number literal (checks by
`native_decide`; under `decide +kernel` the kernel would unfold `ofLE`). -/
elab "elf_file " file:str : term => do
  let bytes ← IO.FS.readBinFile (← NoCompiler.Deployment.ELF.elabFilePath file.getString)
  if bytes.size ≤ elfFileLiteralMax then
    let literals : Array (TSyntax `term) := bytes.data.map fun b =>
      ⟨Syntax.mkNumLit (toString b.toNat)⟩
    elabTerm (← `(ByteArray.mk #[$[$literals],*])) none
  else
    return mkApp2 (mkConst ``ofLE) (mkRawNatLit bytes.size) (mkRawNatLit (leOf bytes 0 bytes.size))

/-- A decided `isSome` names the value (for results without decidable equality, as `Elf`). -/
theorem eq_some_getD {α} {o : Option α} {d : α} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o <;> simp_all

theorem parse_getD {b : ByteArray} {d : Image} (h : (parse b).isSome = true) :
    parse b = some ((parse b).getD d) := by
  cases e : parse b <;> simp_all


end NoCompiler.Deployment.Replacement.InPlace
