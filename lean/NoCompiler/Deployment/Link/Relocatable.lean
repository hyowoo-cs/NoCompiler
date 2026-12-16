import NoCompiler.Deployment.ELF.Image
import NoCompiler.Deployment.Link.RV64Object

/-! A shared, field-patching part of the static linker model.
Resolution, signed-range checks, and relaxation are separate from field encoding. -/
namespace NoCompiler.Deployment.Link.Relocatable
set_option maxRecDepth 2048

open NoCompiler.Deployment.Link.RV64Object (fixAuipc fixJalr)

abbrev Address := BitVec 64

inductive Kind where
  | riscvCall
  | riscvBranch
  | riscvJal
  | riscvRvcJump
  | riscvPcRelHi20
  | riscvPcRelLo12I
  | riscvPcRelLo12S
  | a64Call26
  | a64Jump26
  | a64CondBranch19
  | a64Adrp
  | a64AddLo12
  | a64LoadStoreLo12 (scale : Nat)
  | thumbCall
  | thumbJump24
  | thumbMovw
  | thumbMovt
  | armAbs32
  deriving DecidableEq, Repr

structure Relocation where
  offset : Nat
  symbol : Nat
  addend : Address
  kind : Kind
  /-- Matching AUIPC offset for paired PCREL_LO12 relocations. -/
  highOffset : Option Nat := none
  deriving DecidableEq, Repr

/-- Inputs to the individual instruction-field encoders. ADRP depends on page numbers. -/
def operand (kind : Kind) (place target : Address) : Address :=
  match kind with
  | .riscvCall | .riscvBranch | .riscvJal | .riscvRvcJump | .riscvPcRelHi20
  | .riscvPcRelLo12I | .riscvPcRelLo12S
  | .a64Call26 | .a64Jump26 | .a64CondBranch19 | .thumbCall | .thumbJump24 => target - place
  | .a64Adrp => (target >>> 12) - (place >>> 12)
  | .a64AddLo12 | .a64LoadStoreLo12 _ => target &&& 0xfff#64
  | .thumbMovw | .thumbMovt | .armAbs32 => target

/-- Relocations encoded from a byte displacement between target and instruction. -/
def Kind.pcRelative : Kind → Bool
  | .riscvCall | .riscvBranch | .riscvJal | .riscvRvcJump | .riscvPcRelHi20
  | .riscvPcRelLo12I | .riscvPcRelLo12S
  | .a64Call26 | .a64Jump26 | .a64CondBranch19 | .thumbCall | .thumbJump24 => true
  | _ => false

/-- When both addresses are in the same section, byte-displacement relocations
    encode a value independent of that section's placement. -/
theorem operand_local {kind : Kind} (relative : kind.pcRelative = true)
    (base site target : Address) :
    operand kind (base + site) (base + target) = target - site := by
  cases kind <;> simp [Kind.pcRelative] at relative <;> simp [operand] <;> bv_omega


def relocationOperand (r : Relocation) (base : Address) (symbols : Nat → Address) : Address :=
  let pcOffset := match r.kind with
    | .riscvPcRelLo12I | .riscvPcRelLo12S => r.highOffset.getD r.offset
    | _ => r.offset
  operand r.kind (base + BitVec.ofNat 64 pcOffset) (symbols r.symbol + r.addend)

private def replaceBits (word mask value : BitVec 32) : BitVec 32 :=
  (word &&& ~~~mask) ||| (value &&& mask)

private def thumbBranch (word : BitVec 32) (delta : Address) : BitVec 32 :=
  let d := delta.setWidth 32
  let s := (d >>> 24) &&& 1
  let i1 := (d >>> 23) &&& 1
  let i2 := (d >>> 22) &&& 1
  let j1 := ~~~(i1 ^^^ s) &&& 1
  let j2 := ~~~(i2 ^^^ s) &&& 1
  let imm10 := (d >>> 12) &&& 0x3ff
  let imm11 := (d >>> 1) &&& 0x7ff
  replaceBits word 0x2fff07ff
    ((s <<< 10) ||| imm10 ||| (j1 <<< 29) ||| (j2 <<< 27) ||| (imm11 <<< 16))

/-- Decode the signed implicit addend of an ELF32 Thumb B.W REL field. -/
def thumbBranchAddend (word : BitVec 32) : Int :=
  let a := word.toNat % 2^16
  let b := word.toNat / 2^16
  let s := a / 2^10 % 2
  let i1 := 1 - ((b / 2^13 % 2 + s) % 2)
  let i2 := 1 - ((b / 2^11 % 2 + s) % 2)
  (BitVec.ofNat 25 (s * 2^24 + i1 * 2^23 + i2 * 2^22 +
    (a % 2^10) * 2^12 + (b % 2^11) * 2)).toInt

private def thumbMove (word : BitVec 32) (imm : BitVec 32) : BitVec 32 :=
  replaceBits word 0x70ff040f
    (((imm >>> 12) &&& 0xf) ||| (((imm >>> 11) &&& 1) <<< 10) |||
      (((imm >>> 8) &&& 7) <<< 28) ||| ((imm &&& 0xff) <<< 16))

/-- Encode a single 32-bit little-endian instruction field. For RISC-V CALL, the
    first word uses hi20; the second instruction is handled by fixJalr. -/
def patchWord (kind : Kind) (word : BitVec 32) (value : Address) : BitVec 32 :=
  let low := value.setWidth 32
  match kind with
  | .riscvCall | .riscvPcRelHi20 => fixAuipc word low
  | .riscvPcRelLo12I => fixJalr word low
  | .riscvPcRelLo12S =>
    replaceBits word 0xfe000f80 (((low &&& 0xfe0) <<< 20) ||| ((low &&& 0x1f) <<< 7))
  | .riscvBranch =>
    replaceBits word 0xfe000f80
      (((low &&& 0x1000) <<< 19) ||| ((low &&& 0x7e0) <<< 20) |||
        ((low &&& 0x1e) <<< 7) ||| ((low &&& 0x800) >>> 4))
  | .riscvJal =>
    replaceBits word 0xfffff000
      (((low &&& 0x100000) <<< 11) ||| ((low &&& 0x7fe) <<< 20) |||
        ((low &&& 0x800) <<< 9) ||| (low &&& 0xff000))
  | .riscvRvcJump =>
    replaceBits word 0x1ffc
      (((low &&& 0x800) <<< 1) ||| ((low &&& 0x10) <<< 7) |||
        ((low &&& 0x300) <<< 1) ||| ((low &&& 0x400) >>> 2) |||
        ((low &&& 0x40) <<< 1) ||| ((low &&& 0x80) >>> 1) |||
        ((low &&& 0xe) <<< 2) ||| ((low &&& 0x20) >>> 3))
  | .a64Call26 | .a64Jump26 => replaceBits word 0x03ffffff (low >>> 2)
  | .a64CondBranch19 => replaceBits word 0x00ffffe0 ((low >>> 2) <<< 5)
  | .a64Adrp =>
    replaceBits word 0x60ffffe0 (((low &&& 3) <<< 29) ||| (((low >>> 2) &&& 0x7ffff) <<< 5))
  | .a64AddLo12 => replaceBits word 0x003ffc00 (low <<< 10)
  | .a64LoadStoreLo12 scale => replaceBits word 0x003ffc00 ((low >>> scale) <<< 10)
  | .thumbCall | .thumbJump24 => thumbBranch word value
  | .thumbMovw => thumbMove word low
  | .thumbMovt => thumbMove word (low >>> 16)
  | .armAbs32 => low

theorem patchThumbMove (word imm : BitVec 32) (top : Bool) :
    patchWord (if top then .thumbMovt else .thumbMovw) word (imm.setWidth 64) =
      let value := if top then imm >>> 16 else imm
      word &&& 0x8f00fbf0 ||| ((((value >>> 12) &&& 0xf) |||
        (((value >>> 11) &&& 1) <<< 10) ||| (((value >>> 8) &&& 7) <<< 28) |||
        ((value &&& 0xff) <<< 16)) &&& 0x70ff040f) := by
  have narrow : (imm.setWidth 64).setWidth 32 = imm := by bv_decide
  cases top <;> simp [patchWord, thumbMove, replaceBits, narrow]

private def readWord (bytes : ByteArray) (p : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (NoCompiler.Deployment.ELF.Image.le bytes p 4)

private def writeWord (bytes : ByteArray) (p : Nat) (word : BitVec 32) (width := 4) : ByteArray :=
  ⟨(List.range width).foldl
    (fun out i => out.set! (p + i) (UInt8.ofNat (word.toNat / 256 ^ i))) bytes.data⟩

/-- Apply a resolved relocation to the corresponding field(s). -/
def apply (bytes : ByteArray) (relocation : Relocation) (value : Address) : ByteArray :=
  let p := relocation.offset
  let width := if relocation.kind = .riscvRvcJump then 2 else 4
  let first := writeWord bytes p (patchWord relocation.kind (readWord bytes p) value) width
  if relocation.kind = .riscvCall then
    writeWord first (p + 4) (fixJalr (readWord bytes (p + 4)) (value.setWidth 32))
  else first

/-- Link the supported fields at a chosen placement. This model does not relax instructions. -/
def linkBytes (bytes : ByteArray) (relocations : List Relocation) (base : Address)
    (symbols : Nat → Address) : ByteArray :=
  relocations.foldl (fun out r => apply out r (relocationOperand r base symbols)) bytes

private theorem foldPatchCongr {α β : Type} (xs : List α) (seed : β)
    {left right : β → α → β}
    (same : ∀ x ∈ xs, ∀ state, left state x = right state x) :
    xs.foldl left seed = xs.foldl right seed := by
  induction xs generalizing seed with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.foldl_cons]
    rw [same head (List.mem_cons_self ..)]
    exact ih _ (fun x hx => same x (List.mem_cons_of_mem _ hx))

/-- Layouts giving the same input to every relocation encoder give the same linked bytes. -/
theorem link_bytes_congr (bytes : ByteArray) (relocations : List Relocation)
    {base base' : Address} {symbols symbols' : Nat → Address}
    (same : ∀ r ∈ relocations, relocationOperand r base symbols = relocationOperand r base' symbols') :
    linkBytes bytes relocations base symbols = linkBytes bytes relocations base' symbols' := by
  unfold linkBytes
  apply foldPatchCongr
  intro r hr state
  rw [same r hr]

end NoCompiler.Deployment.Link.Relocatable
