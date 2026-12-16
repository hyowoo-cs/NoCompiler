import NoCompiler.Deployment.Binding.RV64Canonical
import NoCompiler.Deployment.Link.RV64CallPair

/-! Bind a terminal, non-relaxable ELF64 RISC-V CALL or CALL_PLT relocation. -/
namespace NoCompiler.Deployment.Binding.RV64CallPair

open NoCompiler NoCompiler.Deployment.ELF.Image
open NoCompiler.Machine (Byte)
open NoCompiler.Deployment.Link.RV64Object (fixAuipc fixJalr)

structure Site where
  offset : Nat
  kind : Nat
  symbolTable : Nat
  symbol : Nat
  addend : Word
  auipc : BitVec 32
  jalr : BitVec 32
  deriving DecidableEq, Repr

/-- Read the relocation, symbol reference and the exact two raw instructions.
    The relocation parser already rejects any RISC-V ALIGN or RELAX entry in the section. -/
def resolve (file : ByteArray) (sectionIndex offset length : Nat) : Option Site := do
  let (sectionStart, sec, entries) ← Relocatable.parseEntriesAt file .rv64 sectionIndex
  let finish := offset + length
  if le file 48 4 % 2 != 0 || length ≤ 8 || offset % 4 != 0 || length % 4 != 0 ||
      sec.bytes.size < finish then none
  let [entry] := entries.filter (fun e =>
    e.field.offset < finish && offset < e.field.offset + e.field.width) | none
  if (entry.kind != 18 && entry.kind != 19) || entry.field.width != 8 ||
      entry.field.offset + 8 != finish then none
  let addend ← entry.addend
  let auipc := BitVec.ofNat 32 (le file (sectionStart + entry.field.offset) 4)
  let jalr := BitVec.ofNat 32 (le file (sectionStart + entry.field.offset + 4) 4)
  if auipc &&& 0xfff != 0x97 || jalr &&& 0xfffff != 0x000080e7 then none
  return ⟨entry.field.offset, entry.kind, entry.symbolTable, entry.symbol, BitVec.ofNat 64 addend,
    auipc, jalr⟩

def Site.target (site : Site) (symbols : Nat → Nat → Word) : Word :=
  symbols site.symbolTable site.symbol + site.addend

def Site.words (site : Site) (base : Nat) (symbols : Nat → Nat → Word) : Array (BitVec 32) :=
  let delta := (site.target symbols - BitVec.ofNat 64 (base + site.offset)).setWidth 32
  #[fixAuipc site.auipc delta, fixJalr site.jalr delta]

def Site.bytes (site : Site) (base : Nat) (symbols : Nat → Nat → Word) : CodeBytes :=
  rvBytes site.offset ⟨0, site.words base symbols⟩

def Holds (sec : Relocatable.Section) (site : Site) (base : Nat)
    (symbols : Nat → Nat → Word) (mem : Word → Byte) : Prop :=
  Relocatable.Holds sec base mem ∧ InMem (site.bytes base symbols) base mem

def preserves (left right : Site) : Bool := decide (left = right)

def callWords (delta : BitVec 32) : Array (BitVec 32) :=
  #[fixAuipc 0x97 delta, fixJalr 0x000080e7 delta]

theorem inMemThroughCall {sec : Relocatable.Section} {site : Site} {offset base : Nat}
    {symbols : Nat → Nat → Word} {mem : Word → Byte} {prefixBytes : Array UInt8} {delta : BitVec 32}
    (checked : Relocatable.check sec offset prefixBytes = true)
    (loaded : Holds sec site base symbols mem)
    (auipc : site.auipc &&& 0xfff = 0x97)
    (jalr : site.jalr &&& 0xfffff = 0x000080e7)
    (target : BitVec.ofNat 64 (base + site.offset) + delta.signExtend 64 = site.target symbols) :
    InMem ⟨offset, prefixBytes⟩ base mem ∧
      InMem (rvBytes site.offset ⟨0, callWords delta⟩) base mem := by
  refine ⟨Relocatable.inMem checked loaded.1, ?_⟩
  have linked := loaded.2
  have disp : (site.target symbols - BitVec.ofNat 64 (base + site.offset)).setWidth 32 = delta := by
    rw [← target]
    bv_decide
  unfold Site.bytes Site.words at linked
  rw [disp] at linked
  have hi : fixAuipc site.auipc delta = fixAuipc 0x97 delta := by
    unfold fixAuipc
    congr 1
  have lo : fixJalr site.jalr delta = fixJalr 0x000080e7 delta := by
    unfold fixJalr
    congr 1
  simpa only [hi, lo, callWords] using linked

open NoCompiler.ISA.RV64

private def linear (i : Instr) : Bool :=
  match i with
  | .jal .. | .branch .. => false
  | _ => RV64Canonical.safe i

/-- Restrict the prefix to ordinary instructions that advance to the next word. -/
def checkedPrefix (ws : Array (BitVec 32)) : Bool :=
  ws.all fun w => (decode w).all linear

private theorem advance {i : Instr} {s t : State}
    (checked : linear i = true) (executed : exec i s = some t) : t.pc = s.pc + 4 := by
  cases i <;> simp only [linear, RV64Canonical.safe, Mixed.Instr.relocatesPc,
    Bool.and_eq_true, Bool.false_eq_true, and_false] at checked
  all_goals simp only [exec] at executed
  all_goals try contradiction
  all_goals try (split at executed <;> try contradiction)
  all_goals exact congrArg State.pc (Option.some.inj executed).symm

private theorem stepAdvances {base : Word} {ws : Array (BitVec 32)} {s t : State}
    (checked : checkedPrefix ws = true) (stepped : Step ⟨base, ws⟩ .top s t) :
    t.pc = s.pc + 4 := by
  obtain ⟨i, decoded, _, _⟩ := stepped.instrOk
  have verdict : linear i = true := by
    unfold Code.instr Code.fetch at decoded
    dsimp only at decoded
    split at decoded
    · rename_i alignedPc
      have bound : (s.pc - base).toNat / 4 < ws.size := by
        by_cases inRange : (s.pc - base).toNat / 4 < ws.size
        · exact inRange
        · rw [Array.getElem?_eq_none (Nat.le_of_not_gt inRange)] at decoded
          contradiction
      have ok := Array.all_eq_true.mp checked _ bound
      rw [Array.getElem?_eq_getElem bound] at decoded
      change (decode ws[(s.pc - base).toNat / 4]).all linear = true at ok
      change decode ws[(s.pc - base).toNat / 4] = some i at decoded
      rwa [decoded] at ok
    · contradiction
  cases stepped with
  | exec _ atPc _ executed =>
    rw [decoded] at atPc
    cases Option.some.inj atPc
    exact advance verdict executed
  | sys _ atPc _ _ =>
    rw [decoded] at atPc
    cases Option.some.inj atPc
    simp [linear, RV64Canonical.safe] at verdict

def callAddress (base : Word) (count : Nat) : Word := base + BitVec.ofNat 64 (count * 4)

def callDomain (base : Word) (count : Nat) : Dom :=
  [(base, count * 4), (callAddress base count, 1), (callAddress base count + 4, 1)]

def callImage (base : Word) (ws : Array (BitVec 32)) (delta : BitVec 32) : Code :=
  ⟨base, (ws.push (fixAuipc 0x97 delta)).push (fixJalr 0x000080e7 delta)⟩

private theorem callOffset {base : Word} {count : Nat} (fit : count * 4 < 2^64) :
    (callAddress base count - base).toNat = count * 4 := by
  unfold callAddress
  have h : base + BitVec.ofNat 64 (count * 4) - base = BitVec.ofNat 64 (count * 4) := by bv_omega
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem nextOffset {base : Word} {count : Nat} (fit : count * 4 + 4 < 2^64) :
    (callAddress base count + 4 - base).toNat = count * 4 + 4 := by
  have h : callAddress base count + 4 - base = BitVec.ofNat 64 (count * 4 + 4) := by
    unfold callAddress
    rw [BitVec.ofNat_add]
    bv_omega
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem callDomainIn (base : Word) (ws : Array (BitVec 32)) (st : State) :
    Rel.inRun (callDomain base ws.size) st ↔
      Rel.inRun (RV64Canonical.dom base ws) st ∨
        ((st.pc = callAddress base ws.size ∨ st.pc = callAddress base ws.size + 4) ∧ st.exit = none) := by
  have same (q : Word) : (st.pc - q).toNat < 1 ↔ st.pc = q := by
    constructor
    · intro h
      have zero : (st.pc - q).toNat = 0 := by omega
      have bits : st.pc - q = 0 := BitVec.eq_of_toNat_eq zero
      bv_omega
    · intro h
      simp [h]
  simp only [Rel.inRun, callDomain, RV64Canonical.dom, Machine.Dom.mem, List.any_cons,
    List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, same]
  exact ⟨fun ⟨loc, live⟩ => loc.elim (fun h => .inl ⟨h, live⟩) (fun h => .inr ⟨h, live⟩),
    fun h => h.elim (fun ⟨loc, live⟩ => ⟨.inl loc, live⟩) (fun ⟨loc, live⟩ => ⟨.inr loc, live⟩)⟩

private theorem prefixFetch {base pc : Word} {ws : Array (BitVec 32)} {delta : BitVec 32}
    (inside : (RV64Canonical.dom base ws).mem pc) :
    (⟨base, ws⟩ : Code).fetch pc = (callImage base ws delta).fetch pc := by
  simp only [RV64Canonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq] at inside
  unfold Code.fetch callImage
  dsimp only
  split
  · rw [Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega),
      Array.getElem?_push, ite_eq_right (by omega)]
  · rfl

private theorem firstFetch {base : Word} {ws : Array (BitVec 32)} {delta : BitVec 32}
    (fit : ws.size * 4 < 2^64) :
    (callImage base ws delta).fetch (callAddress base ws.size) = some (fixAuipc 0x97 delta) := by
  simp [Code.fetch, callImage, callOffset fit, Array.getElem?_push]

private theorem secondFetch {base : Word} {ws : Array (BitVec 32)} {delta : BitVec 32}
    (fit : ws.size * 4 + 4 < 2^64) :
    (callImage base ws delta).fetch (callAddress base ws.size + 4) =
      some (fixJalr 0x000080e7 delta) := by
  unfold Code.fetch callImage
  dsimp only
  rw [nextOffset fit]
  have remainder : (ws.size * 4 + 4) % 4 = 0 := by omega
  have index : (ws.size * 4 + 4) / 4 = ws.size + 1 := by omega
  simp only [remainder, index, ite_true]
  rw [show ws.size + 1 = (ws.push (fixAuipc 0x97 delta)).size by simp]
  exact Array.getElem?_push_size

/-- Transport a checked RV64 prefix through a terminal call pair. -/
theorem placedTerminal {base target : Word} {left right : Array (BitVec 32)} {delta : BitVec 32}
    {o : Rel.Obs} {s l r : State}
    (size : left.size = right.size) (fit : left.size * 4 + 4 < 2^64)
    (outsideTarget : ¬ (callDomain base left.size).mem target)
    (range : delta.slt 0x7ffff800#32) (alignedTarget : aligned target 4)
    (reaches : callAddress base left.size + delta.signExtend 64 = target)
    (entry : s.pc = base) (linearL : checkedPrefix left = true) (linearR : checkedPrefix right = true)
    (checked : ∀ u v, Rel.Run ⟨base, left⟩ (RV64Canonical.dom base left) s u →
      Rel.Run ⟨base, right⟩ (RV64Canonical.dom base right) s v → o.Eq s u v)
    (runL : Rel.Run (callImage base left delta) (callDomain base left.size) s l)
    (runR : Rel.Run (callImage base right delta) (callDomain base left.size) s r) :
    o.Eq s l r := by
  have narrow : left.size * 4 < 2^64 := by omega
  have sameDom : RV64Canonical.dom base left = RV64Canonical.dom base right := by
    simp [RV64Canonical.dom, size]
  have outsideBody : ¬ (RV64Canonical.dom base left).mem (callAddress base left.size) := by
    simp only [RV64Canonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil,
      Bool.or_false, decide_eq_true_eq, callOffset narrow, Nat.lt_irrefl, not_false_eq_true]
  have noMiddle (a b : State) (inBody : (RV64Canonical.dom base left).mem a.pc)
      (next : b.pc = a.pc + 4) : b.pc ≠ callAddress base left.size + 4 := by
    intro middle
    have first : a.pc = callAddress base left.size := by rw [next] at middle; bv_omega
    exact outsideBody (first ▸ inBody)
  have start : s.pc ≠ callAddress base left.size + 4 := by
    intro h
    have zero : (callAddress base left.size + 4 - base).toNat = 0 := by
      rw [← h, entry]
      simp
    rw [nextOffset fit] at zero
    omega
  apply Link.RV64CallPair.equivThroughCall (callDomainIn base left) outsideBody outsideTarget
    (fun _ => prefixFetch) (fun _ hp => prefixFetch (sameDom ▸ hp))
    (fun a b hp step => noMiddle a b hp (stepAdvances linearL step))
    (fun a b hp step => noMiddle a b hp (stepAdvances linearR step))
    (firstFetch narrow) (secondFetch fit)
    (by rw [size]; exact firstFetch (size ▸ narrow))
    (by rw [size]; exact secondFetch (size ▸ fit))
    range reaches alignedTarget start _ runL runR
  intro u v leftRun rightRun
  exact checked u v leftRun (sameDom ▸ rightRun)

end NoCompiler.Deployment.Binding.RV64CallPair
