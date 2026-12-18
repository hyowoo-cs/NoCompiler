import NoCompiler.Deployment.Binding.Armv7EM
import NoCompiler.Deployment.Binding.Relocatable
import Std.Tactic.BVDecide

/-! Relocation-independent byte bindings for executable sections in ARM ELF32 objects. -/
namespace NoCompiler.Deployment.Binding.ThumbObject

open NoCompiler.ISA.Armv7EM

abbrev Section := Relocatable.Section
abbrev Holds (sec : Section) (address : Nat) (mem : Addr32 → Byte) :=
  Relocatable.Holds sec address mem
abbrev check := Relocatable.check

/-- Read a Thumb ELF32 executable section and its REL or RELA fields. -/
def parse (file : ByteArray) (index : Nat) : Option Section :=
  Relocatable.parse file .thumb index

/-- A checked slice loads as Thumb code at every placement, for arbitrary relocation values. -/
theorem loaded {file : ByteArray} {index offset address : Nat} {sec : Section}
    {code : Code} {mem : Addr32 → Byte}
    (_parsed : parse file index = some sec)
    (ok : check sec offset (thumbBytes offset code).bytes = true)
    (placed : Holds sec address mem) (base : code.base = BitVec.ofNat 32 (address + offset)) :
    code.Loaded mem :=
  thumbBytes_loaded (Relocatable.inMem ok placed) base

end NoCompiler.Deployment.Binding.ThumbObject

namespace NoCompiler.Deployment.Binding.ThumbObject

open NoCompiler.ISA.Armv7EM

private theorem addEven (a b : Addr32) (ha : a.getLsbD 0 = false)
    (hb : b.getLsbD 0 = false) : (a + b).getLsbD 0 = false := by
  bv_decide

/-- Fetch from a section-relative halfword index, independent of the section's link address. -/
theorem fetch16_at_offset (base : Addr32) (ws : Array Halfword) (off : Addr32)
    (hb : base.getLsbD 0 = false) (ho : off.getLsbD 0 = false) :
    (⟨base, ws⟩ : Code).fetch16 (base + off) =
      if off.toNat % 2 = 0 then ws[off.toNat / 2]? else none := by
  have delta : base + off - base = off := by bv_decide
  change (if (base + off).getLsbD 0 then none else
    if (base + off - base).toNat % 2 = 0 then ws[(base + off - base).toNat / 2]? else none) = _
  rw [addEven base off hb ho, delta]
  rfl

/-- Mixed-width fetch at a relative offset is invariant under changing the even base.
    The second halfword of a wide instruction uses the same relative index. -/
theorem fetchRaw_at_offset (base : Addr32) (ws : Array Halfword) (off : Addr32)
    (hb : base.getLsbD 0 = false) (ho : off.getLsbD 0 = false) :
    (⟨base, ws⟩ : Code).fetchRaw (base + off) =
      (⟨0#32, ws⟩ : Code).fetchRaw off := by
  have ho2 := addEven off 2#32 ho (by decide)
  unfold Code.fetchRaw
  rw [fetch16_at_offset base ws off hb ho]
  have h0 := fetch16_at_offset 0#32 ws off (by decide) ho
  simp only [BitVec.zero_add] at h0
  rw [h0]
  simp only [BitVec.add_assoc]
  rw [fetch16_at_offset base ws (off + 2#32) hb ho2]
  have h02 := fetch16_at_offset 0#32 ws (off + 2#32) (by decide) ho2
  simp only [BitVec.zero_add] at h02
  rw [h02]

end NoCompiler.Deployment.Binding.ThumbObject
