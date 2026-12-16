import NoCompiler.Deployment.Binding.Basic

/-! Raw executable sections of little-endian ELF relocatable objects.
Relocation fields are checked before binding a slice; their values are not assumed. -/
namespace NoCompiler.Deployment.Binding.Relocatable

open NoCompiler.Deployment.ELF.Image (le)
open NoCompiler.Machine (Byte)

inductive Isa where
  | rv64
  | aarch64
  | thumb
  deriving DecidableEq, Repr

private def machine : Isa → Nat
  | .rv64 => 243
  | .aarch64 => 183
  | .thumb => 40

private def wide (isa : Isa) : Bool := isa != .thumb

structure Field where
  offset : Nat
  width : Nat
  deriving DecidableEq, Repr

structure Section where
  bytes : Array UInt8
  fields : List Field
  deriving DecidableEq

/-- Supported relocation footprints. ALIGN and RELAX are intentionally rejected. -/
def relocationWidth (isa : Isa) (kind : Nat) : Option Nat :=
  if kind = 0 then some 0 else
  match isa with
  | .thumb =>
    if kind = 2 || kind = 3 || kind = 10 || (28 ≤ kind && kind ≤ 30) ||
      (42 ≤ kind && kind ≤ 51) then some 4 else none
  | .aarch64 =>
    if kind = 257 then some 8
    else if kind = 259 || kind = 262 then some 2
    else if kind = 258 || kind = 261 || (273 ≤ kind && kind ≤ 280) ||
      (282 ≤ kind && kind ≤ 286) || kind = 299 then some 4 else none
  | .rv64 =>
    if kind = 2 || kind = 18 || kind = 19 then some 8
    else if kind = 44 || kind = 45 then some 2
    else if kind = 1 || kind = 16 || kind = 17 || (23 ≤ kind && kind ≤ 28) ||
      kind = 57 then some 4 else none

private def entrySize (isa : Isa) : Nat := if wide isa then 64 else 40

/-- The relocation-table and symbol-table information attached to a field. -/
structure Entry where
  field : Field
  kind : Nat
  symbolTable : Nat
  symbol : Nat
  addend : Option Nat
  deriving DecidableEq, Repr

private def sectionEntries (file : ByteArray) (isa : Isa) (shoff count index size : Nat) :
    Option (List Entry) := do
  let mut fields := []
  let fieldBytes := if wide isa then 8 else 4
  for n in List.range count do
    let h := shoff + entrySize isa * n
    let kind := le file (h + 4) 4
    if (kind = 4 || kind = 9) &&
        le file (h + if wide isa then 44 else 28) 4 = index then
      let offset := le file (h + if wide isa then 24 else 16) fieldBytes
      let bytes := le file (h + if wide isa then 32 else 20) fieldBytes
      let stride := fieldBytes * (if kind = 4 then 3 else 2)
      if le file (h + if wide isa then 56 else 36) fieldBytes != stride ||
        bytes % stride != 0 || file.size < offset + bytes then none
      for j in List.range (bytes / stride) do
        let location := offset + stride * j
        let start := le file location fieldBytes
        let info := le file (location + fieldBytes) fieldBytes
        let radix := if wide isa then 2^32 else 256
        let rkind := info % radix
        let width ← relocationWidth isa rkind
        if width != 0 then
          if size < start + width then none
          let symtab := le file (h + if wide isa then 40 else 24) 4
          let addend := if kind = 4 then some (le file (location + 2 * fieldBytes) fieldBytes)
            else none
          fields := ⟨⟨start, width⟩, rkind, symtab, info / radix, addend⟩ :: fields
  return fields.reverse

/-- Read an executable PROGBITS section and its relocation-table entries. -/
def parseEntriesAt (file : ByteArray) (isa : Isa) (index : Nat) :
    Option (Nat × Section × List Entry) := do
  let isWide := wide isa
  let fieldBytes := if isWide then 8 else 4
  let classByte := if isWide then 2 else 1
  if file.size < (if isWide then 64 else 52) || le file 0 4 != 0x464c457f ||
    le file 4 3 != 0x010100 + classByte || le file 16 2 != 1 ||
    le file 18 2 != machine isa || le file (if isWide then 58 else 46) 2 != entrySize isa then
    none
  let shoff := le file (if isWide then 40 else 32) fieldBytes
  let count := le file (if isWide then 60 else 48) 2
  if index = 0 || count ≤ index || file.size < shoff + entrySize isa * count then none
  let h := shoff + entrySize isa * index
  if le file (h + 4) 4 != 1 || le file (h + 8) fieldBytes / 4 % 2 != 1 then none
  let offset := le file (h + if isWide then 24 else 16) fieldBytes
  let size := le file (h + if isWide then 32 else 20) fieldBytes
  if file.size < offset + size then none
  let entries ← sectionEntries file isa shoff count index size
  return (offset, ⟨(file.extract offset (offset + size)).data, entries.map Entry.field⟩, entries)

/-- Read an executable PROGBITS section, its file offset, and its patch fields. -/
def parseAt (file : ByteArray) (isa : Isa) (index : Nat) : Option (Nat × Section) :=
  (parseEntriesAt file isa index).map fun (offset, sec, _) => (offset, sec)

/-- Read the executable section and patch fields of an ET_REL file. -/
def parse (file : ByteArray) (isa : Isa) (index : Nat) : Option Section :=
  (parseAt file isa index).map Prod.snd

/-- Whether an offset is outside every field the linker can write. -/
def outside (sec : Section) (offset : Nat) : Bool :=
  sec.fields.all (fun f => offset < f.offset || f.offset + f.width ≤ offset)

/-- A linked section in memory, permitting arbitrary contents inside its relocation fields. -/
def Holds (sec : Section) (address : Nat) (mem : BitVec w → Byte) : Prop :=
  ∀ i b, outside sec i = true → sec.bytes[i]? = some b →
    mem (BitVec.ofNat w (address + i)) = b.toBitVec

/-- Check a code slice against the raw bytes and reject every relocation overlap. -/
def check (sec : Section) (offset : Nat) (code : Array UInt8) : Bool :=
  (List.range code.size).all (fun i =>
    outside sec (offset + i) && sec.bytes[offset + i]? == code[i]?)

/-- A checked slice is present at any section placement, regardless of relocation values. -/
theorem inMem {sec : Section} {offset address : Nat} {code : Array UInt8} {mem : BitVec w → Byte}
    (ok : check sec offset code = true) (placed : Holds sec address mem) :
    InMem ⟨offset, code⟩ address mem := by
  intro i hi
  have matchByte := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq, Array.getElem?_eq_getElem hi] at matchByte
  rw [Nat.add_assoc]
  exact placed (offset + i) code[i] matchByte.1 matchByte.2

/-- Decode the lowercase hexadecimal literals written by the proof exporter. -/
def hexBytes (text : String) : ByteArray :=
  let ascii := text.toUTF8
  let nibble (b : UInt8) := if b ≤ 57 then b - 48 else b - 87
  ⟨Array.ofFn (n := ascii.size / 2) fun i =>
    nibble (ascii[2 * i.val]?.getD 48) * 16 + nibble (ascii[2 * i.val + 1]?.getD 48)⟩

/-- Byte-exact file agreement before and after a same-length replacement. -/
def sameOutside (left right : ByteArray) (offset length : Nat) : Bool :=
  left.size == right.size && offset + length ≤ left.size &&
    (left.extract 0 offset).data == (right.extract 0 offset).data &&
    (left.extract (offset + length) left.size).data ==
      (right.extract (offset + length) right.size).data

end NoCompiler.Deployment.Binding.Relocatable
