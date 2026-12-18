import NoCompiler.Deployment.Binding.RV64CallPair
import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.Deployment.Link.RV64DataPair
import NoCompiler.Deployment.ELF.Image

namespace NoCompiler.Deployment.Binding.RV64DataPair

open NoCompiler NoCompiler.ISA.RV64
open NoCompiler.Deployment.ELF.Image (le)

structure Site where
  offset : Nat
  symbolTable : Nat
  symbol : Nat
  anchorTable : Nat
  anchor : Nat
  addend : Word
  high : BitVec 32
  low : BitVec 32
  deriving DecidableEq, Repr

private def localAnchor (file : ByteArray) (tableIndex sym sectionIndex : Nat) : Option Nat := do
  let shoff := le file 40 8
  let count := le file 60 2
  if tableIndex = 0 || count ≤ tableIndex then none
  let table := shoff + tableIndex * 64
  let start := le file (table + 24) 8
  let size := le file (table + 32) 8
  if le file (table + 4) 4 != 2 || le file (table + 56) 8 != 24 ||
      size % 24 != 0 || size < (sym + 1) * 24 || file.size < start + size then none
  let entry := start + sym * 24
  let info := le file (entry + 4) 1
  if !(info == 0 || info == 2 || info == 3) ||
      le file (entry + 6) 2 != sectionIndex then none
  return le file (entry + 8) 8

/-- A LO12_I relocation names the AUIPC's local anchor rather than the data symbol. -/
def resolve (file : ByteArray) (sectionIndex offset length : Nat) : Option Site := do
  let (sectionStart, sec, entries) ← Relocatable.parseEntriesAt file .rv64 sectionIndex
  let finish := offset + length
  if le file 48 4 % 2 != 0 || length ≤ 8 || offset % 4 != 0 || length % 4 != 0 ||
      sec.bytes.size < finish then none
  let within := entries.filter (fun e =>
    e.field.offset < finish && offset < e.field.offset + e.field.width)
  if within.length != 2 then none
  let high ← within.find? (fun e => e.kind == 23 && e.field.width == 4 && e.field.offset + 8 == finish)
  let low ← within.find? (fun e => e.kind == 24 && e.field.width == 4 && e.field.offset + 4 == finish)
  let addend ← high.addend
  if low.addend != some 0 then none
  let anchor ← localAnchor file low.symbolTable low.symbol sectionIndex
  if anchor != high.field.offset then none
  let auipc := BitVec.ofNat 32 (le file (sectionStart + high.field.offset) 4)
  let addi := BitVec.ofNat 32 (le file (sectionStart + low.field.offset) 4)
  let rd := auipc.extractLsb' 7 5
  if rd == 0 || auipc &&& 0x7f != 0x17 || addi &&& 0x707f != 0x13 ||
      addi.extractLsb' 7 5 != rd || addi.extractLsb' 15 5 != rd then none
  return ⟨high.field.offset, high.symbolTable, high.symbol, low.symbolTable, low.symbol, BitVec.ofNat 64 addend, auipc, addi⟩
open NoCompiler.Machine (Byte)
open NoCompiler.Deployment.Link.RV64Object (fixAuipc fixJalr)

def Site.dest (site : Site) : BitVec 5 := site.high.extractLsb' 7 5

def Site.target (site : Site) (symbols : Nat → Nat → Word) : Word :=
  symbols site.symbolTable site.symbol + site.addend

def Site.words (site : Site) (base : Nat) (symbols : Nat → Nat → Word) : Array (BitVec 32) :=
  let displacement := (site.target symbols - BitVec.ofNat 64 (base + site.offset)).setWidth 32
  #[fixAuipc site.high displacement, fixJalr site.low displacement]

def Holds (sec : Relocatable.Section) (site : Site) (base : Nat)
    (symbols : Nat → Nat → Word) (mem : Word → Byte) : Prop :=
  Relocatable.Holds sec base mem ∧ InMem (rvBytes site.offset ⟨0, site.words base symbols⟩) base mem

def preserves (left right : Site) : Bool := decide (left = right)

def dataWords (dest : BitVec 5) (delta : BitVec 32) : Array (BitVec 32) :=
  #[Link.RV64DataPair.first dest delta, Link.RV64DataPair.second dest delta]

theorem inMemThroughData {sec : Relocatable.Section} {site : Site} {base offset : Nat}
    {symbols : Nat → Nat → Word} {mem : Word → Byte} {prefixBytes : Array UInt8} {delta : BitVec 32}
    (checked : Relocatable.check sec offset prefixBytes = true)
    (loaded : Holds sec site base symbols mem)
    (high : site.high &&& 0xfff#32 = 0x17#32 ||| (site.dest.setWidth 32 <<< 7))
    (low : site.low &&& 0xfffff#32 =
      0x13#32 ||| (site.dest.setWidth 32 <<< 7) ||| (site.dest.setWidth 32 <<< 15))
    (reaches : BitVec.ofNat 64 (base + site.offset) + delta.signExtend 64 = site.target symbols) :
    InMem ⟨offset, prefixBytes⟩ base mem ∧ InMem (rvBytes site.offset ⟨0, dataWords site.dest delta⟩) base mem := by
  refine ⟨Relocatable.inMem checked loaded.1, ?_⟩
  have linked := loaded.2
  have disp : (site.target symbols - BitVec.ofNat 64 (base + site.offset)).setWidth 32 = delta := by
    rw [← reaches]
    bv_decide
  have highWord : fixAuipc site.high delta = Link.RV64DataPair.first site.dest delta := by
    unfold Link.RV64DataPair.first fixAuipc
    rw [high]
    generalize site.dest = d
    bv_decide
  have lowWord : fixJalr site.low delta = Link.RV64DataPair.second site.dest delta := by
    unfold Link.RV64DataPair.second fixJalr
    rw [low]
    generalize site.dest = d
    bv_decide
  simpa only [Site.words, disp, highWord, lowWord, dataWords] using linked

abbrev dataAddress := WordPair.address

abbrev dataDomain := WordPair.domain

def dataImage (base : Word) (ws : Array (BitVec 32)) (dest : BitVec 5) (delta : BitVec 32)
    : Code :=
  WordPair.image base ws (Link.RV64DataPair.first dest delta)
    (Link.RV64DataPair.second dest delta)

theorem placedTerminal {base target : Word} {left right : Array (BitVec 32)}
    {dest : BitVec 5} {delta : BitVec 32} {o : Rel.Obs} {s l r : State}
    (proper : Link.RV64DataPair.reg dest ≠ 0) (size : left.size = right.size) (fit : left.size * 4 + 8 < 2^64)
    (range : delta.slt 0x7ffff800#32)
    (reaches : dataAddress base left.size + delta.signExtend 64 = target)
    (entry : s.pc = base) (linearL : RV64CallPair.checkedPrefix left = true) (linearR : RV64CallPair.checkedPrefix right = true)
    (checked : ∀ a b, Rel.Run ⟨base, left⟩ (RV64Canonical.dom base left) s a →
      Rel.Run ⟨base, right⟩ (RV64Canonical.dom base right) s b → o.Eq s a b)
    (runL : Rel.Run (dataImage base left dest delta) (dataDomain base left.size) s l)
    (runR : Rel.Run (dataImage base right dest delta) (dataDomain base left.size) s r) :
    o.Eq s l r := by
  have firstFit : left.size * 4 < 2^64 := by omega
  have secondFit : left.size * 4 + 4 < 2^64 := by omega
  have sameDom : RV64Canonical.dom base left = RV64Canonical.dom base right := by
    simp [RV64Canonical.dom, size]
  have outsideBody : ¬ (RV64Canonical.dom base left).mem (dataAddress base left.size) := by
    simp only [RV64Canonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil,
      Bool.or_false, decide_eq_true_eq, dataAddress, WordPair.address, WordPair.offset base _ firstFit,
      Nat.lt_irrefl, not_false_eq_true]
  have outsideResult : ¬ (dataDomain base left.size).mem (dataAddress base left.size + 8) := by
    have next : dataAddress base left.size + 8 = base + BitVec.ofNat 64 (left.size * 4 + 8) := by
      unfold dataAddress WordPair.address
      rw [BitVec.ofNat_add]
      bv_omega
    simp only [WordPair.domain, Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, decide_eq_true_eq, WordPair.point, next, WordPair.offset base _ fit]
    intro h
    rcases h with h | h | h
    · omega
    · unfold WordPair.address at h
      rw [BitVec.ofNat_add] at h
      bv_omega
    · unfold WordPair.address at h
      rw [BitVec.ofNat_add] at h
      bv_omega
  have noMiddle (a b : State) (inside : (RV64Canonical.dom base left).mem a.pc)
      (next : b.pc = a.pc + 4) : b.pc ≠ dataAddress base left.size + 4 := by
    intro h
    rw [next] at h
    have atSite : a.pc = dataAddress base left.size := by bv_omega
    exact outsideBody (atSite ▸ inside)
  have fetchPrefix (ws : Array (BitVec 32)) (pc : Word) (inside : (RV64Canonical.dom base ws).mem pc) :
      (⟨base, ws⟩ : Code).fetch pc = (dataImage base ws dest delta).fetch pc := by
    simp only [RV64Canonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
      decide_eq_true_eq] at inside
    exact WordPair.prefixFetch inside
  have start : s.pc ≠ dataAddress base left.size + 4 := by
    intro h
    have zero : (dataAddress base left.size + 4 - base).toNat = 0 := by rw [← h, entry]; simp
    rw [WordPair.offsetNext base _ secondFit] at zero
    omega
  apply Link.RV64DataPair.equivThroughData proper (RV64CallPair.callDomainIn base left) outsideBody outsideResult
    (fetchPrefix left) (fun pc hp => fetchPrefix right pc (sameDom ▸ hp))
    (fun a b hp step => noMiddle a b hp (RV64CallPair.stepAdvances linearL step))
    (fun a b hp step => noMiddle a b hp (RV64CallPair.stepAdvances linearR step))
    (WordPair.firstFetch firstFit) (WordPair.secondFetch secondFit)
    (by rw [size]; exact WordPair.firstFetch (size ▸ firstFit))
    (by rw [size]; exact WordPair.secondFetch (size ▸ secondFit))
    range reaches start _ runL runR
  intro a b ranL ranR
  exact checked a b ranL (sameDom ▸ ranR)

end NoCompiler.Deployment.Binding.RV64DataPair
