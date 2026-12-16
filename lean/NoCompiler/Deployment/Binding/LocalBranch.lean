import NoCompiler.Deployment.Binding.Relocatable
import NoCompiler.Deployment.Link.Relocatable

/-! Resolve branch relocations whose symbol is local to the same ELF section.
    Relocations outside the proof window still have unconstrained values. -/
namespace NoCompiler.Deployment.Binding.LocalBranch

open NoCompiler
open NoCompiler.Deployment.ELF.Image (le)
open NoCompiler.Machine (Byte)
open NoCompiler.Deployment.Link.Relocatable (Kind operand patchWord operand_local thumbBranchAddend)

structure Rule where
  site : Nat
  width : Nat
  target : Nat
  kind : Kind
  pcBias : Nat
  raw : BitVec 32
  deriving DecidableEq, Repr

/-- Read a local symbol whose defining section is the selected section. -/
private def localSymbol (file : ByteArray) (isa : Relocatable.Isa)
    (tableIndex sym sectionIndex : Nat) : Option Nat := do
  let thumb := isa == .thumb
  let width := if thumb then 4 else 8
  let shoff := le file (if thumb then 32 else 40) width
  let count := le file (if thumb then 48 else 60) 2
  if tableIndex = 0 || count ≤ tableIndex then none
  let table := shoff + tableIndex * (if thumb then 40 else 64)
  let start := le file (table + if thumb then 16 else 24) width
  let size := le file (table + if thumb then 20 else 32) width
  let stride := if thumb then 16 else 24
  if le file (table + 4) 4 != 2 || le file (table + if thumb then 36 else 56) width != stride ||
      size % stride != 0 || size < (sym + 1) * stride || file.size < start + size then none
  let entry := start + sym * stride
  let info := le file (entry + if thumb then 12 else 4) 1
  if !(info == 0 || info == 2 || info == 3) ||
      le file (entry + if thumb then 14 else 6) 2 != sectionIndex then none
  return le file (entry + if thumb then 4 else 8) width

private def resolveOne (file : ByteArray) (isa : Relocatable.Isa) (secStart secSize sectionIndex : Nat)
    (entry : Relocatable.Entry) : Option Rule := do
  let (kind, mask, op, bound, align) ← match isa, entry.kind with
    | .rv64, 16 => some (.riscvBranch, 0x7f, 0x63, 4096, 2)
    | .rv64, 17 => some (.riscvJal, 0x7f, 0x6f, 1048576, 2)
    | .rv64, 45 => some (.riscvRvcJump, 0xe003, 0xa001, 2048, 2)
    | .aarch64, 280 => some (.a64CondBranch19, 0xff000010, 0x54000000, 1048576, 4)
    | .aarch64, 282 => some (.a64Jump26, 0xfc000000, 0x14000000, 134217728, 4)
    | .thumb, 30 => some (.thumbJump24, 0xd000f800, 0x9000f000, 16777216, 2)
    | _, _ => none
  let symbol ← localSymbol file isa entry.symbolTable entry.symbol sectionIndex
  let raw := BitVec.ofNat 32 (le file (secStart + entry.field.offset) entry.field.width)
  let (addend, pcBias) ← match isa, entry.addend with
    | .thumb, none =>
      if symbol % 2 = 0 then some (thumbBranchAddend raw, 4) else none
    | .thumb, some _ => none
    | _, some a => some ((BitVec.ofNat 64 a).toInt, 0)
    | _, none => none
  let target := Int.ofNat symbol + addend + Int.ofNat pcBias
  let delta := target - Int.ofNat pcBias - Int.ofNat entry.field.offset
  let opcodeMatches := raw &&& mask == op ||
    (isa == .aarch64 && entry.kind == 280 && raw &&& 0x7e000000 == 0x34000000)
  if target < 0 || Int.ofNat secSize ≤ target || delta % Int.ofNat align != 0 ||
      delta < -Int.ofNat bound || Int.ofNat bound ≤ delta || !opcodeMatches then none
  return ⟨entry.field.offset, entry.field.width, target.toNat, kind, pcBias, raw⟩

/-- Every relocation meeting the window must be a supported, complete, disjoint
    local branch field. Resolve the target and addend from the raw object. -/
def resolve (file : ByteArray) (isa : Relocatable.Isa) (sectionIndex offset length : Nat) : Option (List Rule) := do
  let (start, sec, entries) ← Relocatable.parseEntriesAt file isa sectionIndex
  let header := if isa == .thumb then le file 32 4 + sectionIndex * 40
    else le file 40 8 + sectionIndex * 64
  if offset + length > sec.bytes.size || le file (header + 8) 1 / 16 % 2 != 0 then none
  let mut rules := []
  for e in entries do
    if e.field.offset < offset + length && offset < e.field.offset + e.field.width then
      if e.field.offset < offset || offset + length < e.field.offset + e.field.width then none
      let r ← resolveOne file isa start sec.bytes.size sectionIndex e
      if rules.any (fun q => q.site < r.site + r.width && r.site < q.site + q.width) then none
      rules := r :: rules
  return rules.reverse

private def linkedByte (base : Word) (r : Rule) (k : Nat) : Byte :=
  let target := BitVec.ofNat 64 r.target - BitVec.ofNat 64 r.pcBias
  let disp := operand r.kind (base + BitVec.ofNat 64 r.site) (base + target)
  BitVec.ofNat 8 ((patchWord r.kind r.raw disp).toNat / 256 ^ k)

private def expectedByte (r : Rule) (k : Nat) : UInt8 :=
  UInt8.ofNat (linkedByte 0 r k).toNat

/-- The local linker contract: relocations in the resolved list have the field
    bytes produced by the placement and the section-relative symbol resolution. -/
def Holds (sec : Relocatable.Section) (rules : List Rule) (placement : Nat) (mem : BitVec w → Byte) : Prop :=
  Relocatable.Holds sec placement mem ∧
  ∀ r ∈ rules, ∀ k < r.width, mem (BitVec.ofNat w (placement + r.site + k)) =
    linkedByte (BitVec.ofNat 64 placement) r k

private def byteAt (sec : Relocatable.Section) (rules : List Rule) (i : Nat) : Option UInt8 :=
  match rules.find? (fun r => r.site ≤ i && i < r.site + r.width) with
  | some r => some (expectedByte r (i-r.site))
  | none => if Relocatable.outside sec i then sec.bytes[i]? else none

def check (sec : Relocatable.Section) (rules : List Rule) (offset : Nat) (code : Array UInt8) : Bool :=
  rules.all (fun r => r.kind.pcRelative) &&
    (List.range code.size).all (fun i => byteAt sec rules (offset+i) == code[i]?)

/-- Guard both the canonical code bytes and their use at arbitrary placements. -/
theorem inMem {sec : Relocatable.Section} {rules : List Rule} {offset placement : Nat}
    {code : Array UInt8} {mem : BitVec w → Byte}
    (checked : check sec rules offset code = true) (linked : Holds sec rules placement mem) :
    InMem ⟨offset, code⟩ placement mem := by
  intro i hi
  obtain ⟨relative, bytesMatch⟩ := Bool.and_eq_true_iff.mp checked
  have atI := List.all_eq_true.mp bytesMatch i (List.mem_range.mpr hi)
  rw [beq_iff_eq, Array.getElem?_eq_getElem hi] at atI
  unfold byteAt at atI
  rw [Nat.add_assoc]
  split at atI
  · rename_i r found
    have member := List.mem_of_find?_eq_some found
    have span := List.find?_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at span
    let k := offset+i-r.site
    have bound : k < r.width := by dsimp [k]; omega
    have sum : offset+i = r.site+k := by dsimp [k]; omega
    have pcRel := List.all_eq_true.mp relative r member
    rw [sum, ← Nat.add_assoc, linked.2 r member k bound, ← Option.some.inj atI]
    simp only [expectedByte, linkedByte, operand_local pcRel]
    apply BitVec.eq_of_toNat_eq
    simp [k]
  · split at atI
    · rename_i fixed
      exact linked.1 (offset+i) code[i] fixed atI
    · contradiction

/-- The same raw instruction, target offset and relocation kind on both sides
    imply the same field bytes for every placement. -/
def preserves (left right : List Rule) : Bool := decide (left = right)

end NoCompiler.Deployment.Binding.LocalBranch
