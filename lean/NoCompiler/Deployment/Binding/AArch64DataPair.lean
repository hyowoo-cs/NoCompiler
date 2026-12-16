import NoCompiler.Deployment.Binding.AArch64Canonical
import NoCompiler.Deployment.Binding.WordPair
import NoCompiler.Deployment.Link.AArch64DataPair

/-! Bind a terminal AArch64 ADRP/ADD pair to its ELF64 RELA entries. -/
namespace NoCompiler.Deployment.Binding.AArch64DataPair

open NoCompiler
open NoCompiler.Deployment.ELF.Image (le)
open NoCompiler.ISA.AArch64
open NoCompiler.Machine (Byte)
open NoCompiler.Deployment.Link.Relocatable (patchWord)

structure Site where
  offset : Nat
  symbolTable : Nat
  symbol : Nat
  addend : Word
  high : BitVec 32
  low : BitVec 32
  deriving DecidableEq, Repr

def Site.dest (site : Site) : BitVec 5 := site.high.extractLsb' 0 5

/-- Require the two immediate fields to materialize the same symbol and addend in
    the same general-purpose register, with no other relocation in the window. -/
def resolve (file : ByteArray) (sectionIndex offset length : Nat) : Option Site := do
  let (sectionStart, sec, entries) ← Relocatable.parseEntriesAt file .aarch64 sectionIndex
  let finish := offset + length
  if length ≤ 8 || offset % 4 != 0 || length % 4 != 0 || finish > sec.bytes.size then none
  let within := entries.filter (fun e =>
    e.field.offset < finish && offset < e.field.offset + e.field.width)
  if within.length != 2 then none
  let high ← within.find? (fun e => (e.kind == 275 || e.kind == 276) &&
    e.field.width == 4 && e.field.offset + 8 == finish)
  let low ← within.find? (fun e => e.kind == 277 && e.field.width == 4 && e.field.offset + 4 == finish)
  let addend ← high.addend
  if low.symbolTable != high.symbolTable || low.symbol != high.symbol || low.addend != some addend then none
  let highRaw := BitVec.ofNat 32 (le file (sectionStart + high.field.offset) 4)
  let lowRaw := BitVec.ofNat 32 (le file (sectionStart + low.field.offset) 4)
  let rd := highRaw.extractLsb' 0 5
  if highRaw &&& 0x9f000000 != 0x90000000 || lowRaw &&& 0xffc00000 != 0x91000000 ||
      rd == 31 || lowRaw.extractLsb' 0 5 != rd || lowRaw.extractLsb' 5 5 != rd then none
  return ⟨high.field.offset, high.symbolTable, high.symbol, BitVec.ofNat 64 addend, highRaw, lowRaw⟩

def Site.target (site : Site) (symbols : Nat → Nat → Word) : Word :=
  symbols site.symbolTable site.symbol + site.addend

def Site.words (site : Site) (base : Nat) (symbols : Nat → Nat → Word) : Array (BitVec 32) :=
  let target := site.target symbols
  let pages := (target >>> 12) - (BitVec.ofNat 64 (base + site.offset) >>> 12)
  #[patchWord .a64Adrp site.high pages, patchWord .a64AddLo12 site.low target]

def Site.bytes (site : Site) (base : Nat) (symbols : Nat → Nat → Word) : CodeBytes :=
  rvBytes site.offset ⟨0, site.words base symbols⟩

def Holds (sec : Relocatable.Section) (site : Site) (base : Nat)
    (symbols : Nat → Nat → Word) (mem : Word → Byte) : Prop :=
  Relocatable.Holds sec base mem ∧ InMem (site.bytes base symbols) base mem

def preserves (left right : Site) : Bool := decide (left = right)

def dataWords (dest : BitVec 5) (pages : BitVec 21) (low : BitVec 12) : Array (BitVec 32) :=
  #[Link.AArch64DataPair.first dest pages, Link.AArch64DataPair.second dest low]

theorem inMemThroughData {sec : Relocatable.Section} {site : Site} {base offset : Nat}
    {symbols : Nat → Nat → Word} {mem : Word → Byte} {prefixBytes : Array UInt8} {pages : BitVec 21}
    (checked : Relocatable.check sec offset prefixBytes = true)
    (loaded : Holds sec site base symbols mem)
    (high : site.high &&& 0x9f00001f#32 = 0x90000000#32 ||| site.dest.setWidth 32)
    (low : site.low &&& 0xffc003ff#32 = 0x91000000#32 ||| site.dest.setWidth 32 |||
      (site.dest.setWidth 32 <<< 5))
    (fit : (site.target symbols >>> 12) - (BitVec.ofNat 64 (base + site.offset) >>> 12) =
      pages.signExtend 64) :
    InMem ⟨offset, prefixBytes⟩ base mem ∧
      InMem (rvBytes site.offset ⟨0, dataWords site.dest pages ((site.target symbols).extractLsb' 0 12)⟩)
        base mem := by
  refine ⟨Relocatable.inMem checked loaded.1, ?_⟩
  have linked := loaded.2
  unfold Site.bytes Site.words at linked
  dsimp only at linked
  rw [fit] at linked
  have firstWord : patchWord .a64Adrp site.high (pages.signExtend 64) =
      Link.AArch64DataPair.first site.dest pages := by
    unfold Link.AArch64DataPair.first
    change _ &&& 0x9f00001f#32 ||| _ = _ &&& 0x9f00001f#32 ||| _
    rw [high]
    generalize site.dest = dest
    bv_decide
  have secondWord : patchWord .a64AddLo12 site.low (site.target symbols) =
      Link.AArch64DataPair.second site.dest ((site.target symbols).extractLsb' 0 12) := by
    unfold Link.AArch64DataPair.second
    change _ &&& 0xffc003ff#32 ||| _ = _ &&& 0xffc003ff#32 ||| _
    rw [low]
    generalize site.dest = dest
    generalize site.target symbols = target
    bv_decide
  simpa only [firstWord, secondWord, dataWords] using linked

private def linear : Arm64.Instr → Bool
  | .addSubImm .. | .logicalShift .. | .moveWide .. | .nop => true
  | _ => false

def checkedPrefix (ws : Array (BitVec 32)) : Bool :=
  ws.all fun w => (Arm64.decode w).any linear

private theorem checkedAt {base pc : Word} {ws : Array (BitVec 32)} {w : BitVec 32}
    (ok : checkedPrefix ws = true) (fetched : (⟨base, ws⟩ : Code).fetch pc = some w) :
    ∃ i, Arm64.decode w = some i ∧ linear i = true := by
  unfold Code.fetch at fetched
  dsimp only at fetched
  split at fetched
  · have bound : (pc-base).toNat / 4 < ws.size := by
      by_cases h : (pc-base).toNat / 4 < ws.size
      · exact h
      · rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at fetched
        contradiction
    have checked := Array.all_eq_true.mp ok _ bound
    rw [Array.getElem?_eq_getElem bound] at fetched
    rw [Option.some.inj fetched] at checked
    cases h : Arm64.decode w with
    | none => simp [checkedPrefix, h] at checked
    | some i => exact ⟨i, rfl, by simpa only [Option.any_some, h] using checked⟩
  · contradiction

private theorem stepAdvances {base : Word} {ws : Array (BitVec 32)} {s t : Arm64.State}
    (ok : checkedPrefix ws = true) (step : Step ⟨base, ws⟩ .top s t) : t.pc = s.pc + 4 := by
  have advance (i : Arm64.Instr) (h : linear i = true) : (exec i s).pc = s.pc + 4 := by
    have write (width : Arm64.Width) (r : Arm64.Reg) (v : Word) :
        (s.writeReg width r v).pc = s.pc := by cases width <;> cases r <;> rfl
    cases i <;> simp only [linear, Bool.false_eq_true] at h
    all_goals simp only [exec, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.execMoveWide, Arm64.execLogicalShift]
    all_goals repeat' (split <;> try (simp [Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setPState, write]))
    all_goals rfl
  cases step with
  | exec _ atPC _ _ =>
    unfold instrAt at atPC
    cases f : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => rw [f] at atPC; contradiction
    | some w =>
      have ⟨i, decoded, valid⟩ := checkedAt ok f
      simp only [f, Option.bind_some, decoded] at atPC
      cases Option.some.inj atPC
      exact advance _ valid
  | ext _ atPC _ _ =>
    unfold extAt at atPC
    cases f : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => rw [f] at atPC; contradiction
    | some w =>
      obtain ⟨_, decoded, _⟩ := checkedAt ok f
      simp [f, decodeAll, decoded] at atPC
  | svc _ atPC _ _ =>
    unfold instrAt at atPC
    cases f : (⟨base, ws⟩ : Code).fetch s.pc with
    | none => rw [f] at atPC; contradiction
    | some w =>
      obtain ⟨_, decoded, valid⟩ := checkedAt ok f
      simp only [f, Option.bind_some, decoded] at atPC
      cases Option.some.inj atPC
      contradiction

abbrev dataAddress := WordPair.address

abbrev dataDomain := WordPair.domain

def dataImage (base : Word) (ws : Array (BitVec 32)) (dest : BitVec 5) (pages : BitVec 21)
    (target : Word) : Code :=
  WordPair.image base ws (Link.AArch64DataPair.first dest pages)
    (Link.AArch64DataPair.second dest (target.extractLsb' 0 12))

theorem placedTerminal {base target : Word} {left right : Array (BitVec 32)}
    {dest : BitVec 5} {pages : BitVec 21} {o : Rel.Obs} {s l r : Arm64.State}
    (proper : dest ≠ 31#5) (size : left.size = right.size) (fit : left.size * 4 + 8 < 2^64)
    (reaches : (target >>> 12) - (dataAddress base left.size >>> 12) = pages.signExtend 64)
    (entry : s.pc = base) (linearL : checkedPrefix left = true) (linearR : checkedPrefix right = true)
    (checked : ∀ a b, Rel.Run ⟨base, left⟩ (AArch64Canonical.dom base left) s a →
      Rel.Run ⟨base, right⟩ (AArch64Canonical.dom base right) s b → o.Eq s a b)
    (runL : Rel.Run (dataImage base left dest pages target) (dataDomain base left.size) s l)
    (runR : Rel.Run (dataImage base right dest pages target) (dataDomain base left.size) s r) :
    o.Eq s l r := by
  have firstFit : left.size * 4 < 2^64 := by omega
  have secondFit : left.size * 4 + 4 < 2^64 := by omega
  have sameDom : AArch64Canonical.dom base left = AArch64Canonical.dom base right := by
    simp [AArch64Canonical.dom, size]
  have domain (st : Arm64.State) : InD (dataDomain base left.size) st ↔
      InD (AArch64Canonical.dom base left) st ∨
        ((st.pc = dataAddress base left.size ∨ st.pc = dataAddress base left.size + 4) ∧
          st.status = .Running) := by
    simp only [InD, WordPair.domain, AArch64Canonical.dom, Machine.Dom.mem, List.any_cons,
      List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, WordPair.point]
    exact ⟨fun ⟨loc, live⟩ => loc.elim (fun h => .inl ⟨h, live⟩) (fun h => .inr ⟨h, live⟩),
      fun h => h.elim (fun ⟨loc, live⟩ => ⟨.inl loc, live⟩) (fun ⟨loc, live⟩ => ⟨.inr loc, live⟩)⟩
  have outsideBody : ¬ (AArch64Canonical.dom base left).mem (dataAddress base left.size) := by
    simp only [AArch64Canonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil,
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
  have noMiddle (a b : Arm64.State) (inside : (AArch64Canonical.dom base left).mem a.pc)
      (next : b.pc = a.pc + 4) : b.pc ≠ dataAddress base left.size + 4 := by
    intro h
    rw [next] at h
    have atSite : a.pc = dataAddress base left.size := by bv_omega
    exact outsideBody (atSite ▸ inside)
  have fetchPrefix (ws : Array (BitVec 32)) (pc : Word) (inside : (AArch64Canonical.dom base ws).mem pc) :
      (⟨base, ws⟩ : Code).fetch pc = (dataImage base ws dest pages target).fetch pc := by
    simp only [AArch64Canonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
      decide_eq_true_eq] at inside
    exact WordPair.prefixFetch inside
  have start : s.pc ≠ dataAddress base left.size + 4 := by
    intro h
    have zero : (dataAddress base left.size + 4 - base).toNat = 0 := by rw [← h, entry]; simp
    rw [WordPair.offsetNext base _ secondFit] at zero
    omega
  apply Link.AArch64DataPair.equivThroughData proper domain outsideBody outsideResult
    (fetchPrefix left) (fun pc hp => fetchPrefix right pc (sameDom ▸ hp))
    (fun a b hp step => noMiddle a b hp (stepAdvances linearL step))
    (fun a b hp step => noMiddle a b hp (stepAdvances linearR step))
    (WordPair.firstFetch firstFit) (WordPair.secondFetch secondFit)
    (by rw [size]; exact WordPair.firstFetch (size ▸ firstFit))
    (by rw [size]; exact WordPair.secondFetch (size ▸ secondFit))
    reaches start _ runL runR
  intro a b ranL ranR
  exact checked a b ranL (sameDom ▸ ranR)

end NoCompiler.Deployment.Binding.AArch64DataPair
