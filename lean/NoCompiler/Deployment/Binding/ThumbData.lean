import NoCompiler.Deployment.Binding.ThumbCanonical
import NoCompiler.Deployment.Binding.ThumbCall
import NoCompiler.Deployment.Link.ThumbData

namespace NoCompiler.Deployment.Binding.ThumbData
open NoCompiler.Deployment.ELF.Image (le)
open NoCompiler.ISA.Armv7EM
open NoCompiler.Machine (Byte)
open NoCompiler.Deployment.Link.Relocatable (patchWord)

structure Site where
  offset : Nat
  symbolTable : Nat
  symbol : Nat
  dest : BitVec 4
  deriving DecidableEq, Repr

/-- A terminal zero-addend MOVW/MOVT pair for one ELF symbol. -/
def resolve (file : ByteArray) (sectionIndex offset length : Nat) : Option Site := do
  let (sectionStart, sec, entries) ← Relocatable.parseEntriesAt file .thumb sectionIndex
  let finish := offset + length
  if length ≤ 8 || offset % 2 != 0 || length % 2 != 0 || finish > sec.bytes.size then none
  let within := entries.filter (fun e =>
    e.field.offset < finish && offset < e.field.offset + e.field.width)
  if within.length != 2 then none
  let low ← within.find? (fun e => e.kind == 47 && e.field.width == 4 && e.field.offset + 8 == finish)
  let high ← within.find? (fun e => e.kind == 48 && e.field.width == 4 && e.field.offset + 4 == finish)
  if low.addend.isSome || high.addend.isSome || low.symbolTable != high.symbolTable ||
      low.symbol != high.symbol then none
  let movw := BitVec.ofNat 32 (le file (sectionStart + low.field.offset) 4)
  let movt := BitVec.ofNat 32 (le file (sectionStart + high.field.offset) 4)
  let rd := movw.extractLsb' 24 4
  if movw &&& 0xf0ffffff != 0x0000f240 || movt &&& 0xf0ffffff != 0x0000f2c0 ||
      movt.extractLsb' 24 4 != rd || rd == 13 || rd == 15 then none
  return ⟨low.field.offset, low.symbolTable, low.symbol, rd⟩

def preserves (left right : Site) : Bool := decide (left = right)

/-- For a Thumb function symbol the supplied address includes its Thumb mode bit. -/
def Site.target (site : Site) (symbols : Nat → Nat → Addr32) : Addr32 :=
  symbols site.symbolTable site.symbol

open NoCompiler.Deployment.Link.ThumbData (halfwords first second lowWord highWord)

def Holds (sec : Relocatable.Section) (site : Site) (base : Nat)
    (symbols : Nat → Nat → Addr32) (mem : Addr32 → Byte) : Prop :=
  Relocatable.Holds sec base mem ∧
    InMem (thumbBytes site.offset ⟨0, halfwords site.dest (site.target symbols)⟩) base mem

theorem inMemThroughData {sec : Relocatable.Section} {site : Site} {base offset : Nat}
    {symbols : Nat → Nat → Addr32} {mem : Addr32 → Byte} {prefixBytes : Array UInt8}
    (checked : Relocatable.check sec offset prefixBytes = true) (loaded : Holds sec site base symbols mem) :
    InMem ⟨offset, prefixBytes⟩ base mem ∧
      InMem (thumbBytes site.offset ⟨0, halfwords site.dest (site.target symbols)⟩) base mem :=
  ⟨Relocatable.inMem checked loaded.1, loaded.2⟩

abbrev dataAddress := ThumbCall.callAddress

def dataDomain (base : Addr32) (count : Nat) : Dom32 :=
  [(base, count * 2), (dataAddress base count, 1), (dataAddress base count + 4, 1)]

def dataImage (base : Addr32) (ws : Array Halfword) (dest : BitVec 4) (target : Addr32) :
    NoCompiler.ISA.Armv7EM.Code := ⟨base, ws ++ halfwords dest target⟩

private theorem indexedFetch {base : Addr32} {ws : Array Halfword} {dest : BitVec 4} {target : Addr32}
    {n : Nat} (fit : ws.size * 2 + n * 2 < 2^32) (even : base.getLsbD 0 = false) :
    (dataImage base ws dest target).fetch16 (dataAddress base ws.size + BitVec.ofNat 32 (n * 2)) =
      (halfwords dest target)[n]? := by
  have addr : dataAddress base ws.size + BitVec.ofNat 32 (n * 2) =
      base + BitVec.ofNat 32 (ws.size * 2 + n * 2) := by
    unfold dataAddress ThumbCall.callAddress
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have mul (k : Nat) : (BitVec.ofNat 32 (k * 2)).getLsbD 0 = false := by
    rw [BitVec.ofNat_mul]
    bv_decide
  have aligned : (base + BitVec.ofNat 32 (ws.size * 2 + n * 2)).getLsbD 0 = false := by
    rw [show ws.size * 2 + n * 2 = (ws.size + n) * 2 by omega]
    have h := mul (ws.size + n)
    bv_decide
  rw [addr]
  unfold NoCompiler.ISA.Armv7EM.Code.fetch16 dataImage
  dsimp only
  have rem : (ws.size * 2 + n * 2) % 2 = 0 := by omega
  have idx : (ws.size * 2 + n * 2) / 2 = ws.size + n := by omega
  simp only [aligned, Bool.false_eq_true, ite_false, ThumbCall.offsetOf base _ fit, rem, ite_true, idx]
  rw [Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem domainIn (base : Addr32) (ws : Array Halfword) (t : State) :
    InD (dataDomain base ws.size) t ↔ InD (ThumbCanonical.dom base ws) t ∨
      ((t.pc = dataAddress base ws.size ∨ t.pc = dataAddress base ws.size + 4) ∧ t.halted = false) := by
  have point (a b : Addr32) : (a - b).toNat < 1 ↔ a = b := by
    constructor
    · intro h
      have zero : (a - b).toNat = 0 := by omega
      have eq : a - b = 0 := BitVec.eq_of_toNat_eq zero
      bv_omega
    · intro h; simp [h]
  simp only [InD, dataDomain, ThumbCanonical.dom, NoCompiler.Machine.Dom.mem, List.any_cons,
    List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, point]
  exact ⟨fun ⟨loc, live⟩ => loc.elim (fun h => .inl ⟨h, live⟩) (fun h => .inr ⟨h, live⟩),
    fun h => h.elim (fun ⟨loc, live⟩ => ⟨.inl loc, live⟩) (fun ⟨loc, live⟩ => ⟨.inr loc, live⟩)⟩

private theorem fetchPair {base : Addr32} {ws : Array Halfword} {dest : BitVec 4} {target : Addr32}
    (fit : ws.size * 2 + 8 < 2^32) (even : base.getLsbD 0 = false)
    (sp : Link.ThumbData.reg dest ≠ Reg4.sp) (pc : Link.ThumbData.reg dest ≠ Reg4.pc) :
    (dataImage base ws dest target).instr (dataAddress base ws.size) =
      some (.movImm (Link.ThumbData.reg dest) ((target.extractLsb' 0 16).setWidth 32) false false none 4) ∧
    (dataImage base ws dest target).instr (dataAddress base ws.size + 4) =
      some (.movt (Link.ThumbData.reg dest) (target.extractLsb' 16 16)) := by
  have f0 : (dataImage base ws dest target).fetch16 (dataAddress base ws.size) =
      some (first (lowWord dest target)) := by
    have h := indexedFetch (dest := dest) (target := target) (n := 0)
      (by omega : ws.size * 2 + 0 * 2 < 2^32) even (base := base)
    change (dataImage base ws dest target).fetch16 (dataAddress base ws.size + 0#32) = _ at h
    rw [BitVec.add_zero] at h
    exact h
  have f1 : (dataImage base ws dest target).fetch16 (dataAddress base ws.size + 2#32) =
      some (second (lowWord dest target)) :=
    indexedFetch (n := 1) (by omega) even
  have f2 : (dataImage base ws dest target).fetch16 (dataAddress base ws.size + 4) =
      some (first (highWord dest target)) :=
    indexedFetch (n := 2) (by omega) even
  have f3 : (dataImage base ws dest target).fetch16 (dataAddress base ws.size + 4 + 2#32) =
      some (second (highWord dest target)) := by
    rw [BitVec.add_assoc]
    exact indexedFetch (n := 3) (by omega) even
  constructor
  · simp only [NoCompiler.ISA.Armv7EM.Code.instr, NoCompiler.ISA.Armv7EM.Code.fetchRaw, f0, f1,
      Link.ThumbData.wideLow, ite_true, Option.bind_some, decodeRaw, Link.ThumbData.decodeLow _ _ sp pc]
  · simp only [NoCompiler.ISA.Armv7EM.Code.instr, NoCompiler.ISA.Armv7EM.Code.fetchRaw, f2, f3,
      Link.ThumbData.wideHigh, ite_true, Option.bind_some, decodeRaw, Link.ThumbData.decodeHigh _ _ sp pc]

theorem placedTerminal {prof : Profile} {base target : Addr32} {dest : BitVec 4}
    {left right : Array Halfword} {o : Rel.Obs} {s l r : State}
    (sp : Link.ThumbData.reg dest ≠ Reg4.sp) (pc : Link.ThumbData.reg dest ≠ Reg4.pc)
    (size : left.size = right.size) (fit : left.size * 2 + 8 < 2^32)
    (even : (-base).getLsbD 0 = false) (entry : s.pc = base) (clear : s.itState = 0)
    (tailL : ThumbCall.checkedTail left = true) (tailR : ThumbCall.checkedTail right = true)
    (avoidL : ThumbCanonical.checkedAvoid left (BitVec.ofNat 32 (left.size * 2 + 4)) = true)
    (avoidR : ThumbCanonical.checkedAvoid right (BitVec.ofNat 32 (left.size * 2 + 4)) = true)
    (checked : ∀ a b, Rel.Run prof ⟨base, left⟩ (ThumbCanonical.dom base left) s a →
      Rel.Run prof ⟨base, right⟩ (ThumbCanonical.dom base right) s b → o.Eq s a b)
    (runL : Rel.Run prof (dataImage base left dest target) (dataDomain base left.size) s l)
    (runR : Rel.Run prof (dataImage base right dest target) (dataDomain base left.size) s r) :
    o.Eq s l r := by
  have small : left.size * 2 < 2^32 := by omega
  have middle : left.size * 2 + 4 < 2^32 := by omega
  have tailFit : left.size * 2 + 2 < 2^32 := by omega
  have domEq : ThumbCanonical.dom base left = ThumbCanonical.dom base right := by
    simp [ThumbCanonical.dom, size]
  have outsideBody : ¬ (ThumbCanonical.dom base left).mem (dataAddress base left.size) := by
    simp only [ThumbCanonical.dom, NoCompiler.Machine.Dom.mem, List.any_cons, List.any_nil,
      Bool.or_false, decide_eq_true_eq, dataAddress, ThumbCall.callAddress, ThumbCall.offsetOf base _ small,
      Nat.lt_irrefl, not_false_eq_true]
  have advance (n : Nat) : dataAddress base left.size + BitVec.ofNat 32 n =
      base + BitVec.ofNat 32 (left.size * 2 + n) := by
    unfold dataAddress ThumbCall.callAddress
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have advance4 : dataAddress base left.size + 4 = _ := advance 4
  have advance8 : dataAddress base left.size + 8 = _ := advance 8
  have outsideResult : ¬ (dataDomain base left.size).mem (dataAddress base left.size + 8) := by
    have atEnd : (dataAddress base left.size + 8 - base).toNat = left.size * 2 + 8 := by
      rw [advance8, ThumbCall.offsetOf base _ fit]
    have first : dataAddress base left.size + 8 - dataAddress base left.size = 8 := by bv_omega
    have second : dataAddress base left.size + 8 - (dataAddress base left.size + 4) = 4 := by bv_omega
    simp only [dataDomain, NoCompiler.Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, decide_eq_true_eq, atEnd, first, second]
    change ¬ (left.size * 2 + 8 < left.size * 2 ∨ (8 : Nat) < 1 ∨ (4 : Nat) < 1)
    omega
  have away : s.pc ≠ dataAddress base left.size + 4 := by
    intro h
    have zero : (dataAddress base left.size + 4 - base).toNat = 0 := by rw [← h, entry]; simp
    rw [advance4, ThumbCall.offsetOf base _ middle] at zero
    omega
  have evenBase : base.getLsbD 0 = false := by bv_decide
  obtain ⟨firstL, secondL⟩ := fetchPair (ws := left) fit evenBase sp pc (target := target)
  obtain ⟨firstR, secondR⟩ := fetchPair (ws := right) (size ▸ fit) evenBase sp pc (target := target)
  apply Link.ThumbData.equivThroughData sp pc (domainIn base left) outsideBody outsideResult
    (fun _ hp => ThumbCall.sameInstrAppend tailFit tailL hp)
    (fun _ hp => ThumbCall.sameInstrAppend (size ▸ tailFit) tailR (domEq ▸ hp))
    (fun _ _ hp h s => advance4 ▸ ThumbCanonical.stepAvoid even avoidL hp h s)
    (fun _ _ hp h s => advance4 ▸ ThumbCanonical.stepAvoid even avoidR (domEq ▸ hp) h s)
    firstL (by rw [size]; exact firstR) secondL (by rw [size]; exact secondR) clear away _ runL runR
  intro a b ranL ranR
  exact checked a b ranL (domEq ▸ ranR)

end NoCompiler.Deployment.Binding.ThumbData
