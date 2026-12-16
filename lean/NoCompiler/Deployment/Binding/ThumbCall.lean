import NoCompiler.Deployment.Binding.ThumbCanonical
import NoCompiler.Deployment.Link.ThumbCall

/-! Bind the ELF32 REL addend and symbol reference for a terminal Thumb BL. -/
namespace NoCompiler.Deployment.Binding.ThumbCall

open NoCompiler.Deployment.ELF.Image (le)
open NoCompiler.ISA.Armv7EM
open NoCompiler.Machine (Byte)
open NoCompiler.Deployment.Link.Relocatable (patchWord thumbBranchAddend)

structure Site where
  offset : Nat
  symbolTable : Nat
  symbol : Nat
  instruction : BitVec 32
  deriving DecidableEq, Repr

/-- The window contains just one terminal THM_CALL field in BL encoding. -/
def resolve (file : ByteArray) (sectionIndex offset length : Nat) : Option Site := do
  let (sectionStart, sec, entries) ← Relocatable.parseEntriesAt file .thumb sectionIndex
  let finish := offset + length
  if length ≤ 4 || offset % 2 != 0 || length % 2 != 0 || sec.bytes.size < finish then none
  let [entry] := entries.filter (fun e =>
    e.field.offset < finish && offset < e.field.offset + e.field.width) | none
  if entry.kind != 10 || entry.addend.isSome || entry.field.width != 4 ||
      entry.field.offset + 4 != finish then none
  let instruction := BitVec.ofNat 32 (le file (sectionStart + entry.field.offset) 4)
  if instruction &&& 0xd000f800 != 0xd000f000 then none
  return ⟨entry.field.offset, entry.symbolTable, entry.symbol, instruction⟩

/-- The symbol resolver supplies code addresses with the Thumb mode bit cleared.
    The REL instruction addend includes the architectural PC bias of four bytes. -/
def Site.target (site : Site) (symbols : Nat → Nat → Addr32) : Addr32 :=
  symbols site.symbolTable site.symbol + BitVec.ofInt 32 (thumbBranchAddend site.instruction + 4)

def Site.word (site : Site) (base : Nat) (symbols : Nat → Nat → Addr32) : BitVec 32 :=
  let delta := site.target symbols - (BitVec.ofNat 32 (base + site.offset) + 4)
  patchWord .thumbCall site.instruction (delta.signExtend 64)

private def halves (word : BitVec 32) : Array Halfword :=
  #[word.extractLsb' 0 16, word.extractLsb' 16 16]

def Site.bytes (site : Site) (base : Nat) (symbols : Nat → Nat → Addr32) : CodeBytes :=
  thumbBytes site.offset ⟨0, halves (site.word base symbols)⟩

def Holds (sec : Relocatable.Section) (site : Site) (base : Nat)
    (symbols : Nat → Nat → Addr32) (mem : Addr32 → Byte) : Prop :=
  Relocatable.Holds sec base mem ∧ InMem (site.bytes base symbols) base mem

def preserves (left right : Site) : Bool := decide (left = right)

def callHalfwords (delta : BitVec 25) : Array Halfword :=
  halves (Link.ThumbCall.word delta)

theorem inMemThroughCall {sec : Relocatable.Section} {site : Site} {offset base : Nat}
    {symbols : Nat → Nat → Addr32} {mem : Addr32 → Byte} {prefixBytes : Array UInt8} {delta : BitVec 25}
    (checked : Relocatable.check sec offset prefixBytes = true)
    (loaded : Holds sec site base symbols mem)
    (opcode : site.instruction &&& 0xd000f800 = 0xd000f000)
    (target : BitVec.ofNat 32 (base + site.offset) + 4 + delta.signExtend 32 = site.target symbols) :
    InMem ⟨offset, prefixBytes⟩ base mem ∧
      InMem (thumbBytes site.offset ⟨0, callHalfwords delta⟩) base mem := by
  refine ⟨Relocatable.inMem checked loaded.1, ?_⟩
  have call := loaded.2
  unfold Site.bytes Site.word at call
  have disp : site.target symbols - (BitVec.ofNat 32 (base + site.offset) + 4) =
      delta.signExtend 32 := by
    rw [← target]
    bv_omega
  have encoded : patchWord .thumbCall site.instruction ((delta.signExtend 32).signExtend 64) =
      Link.ThumbCall.word delta := by
    have ext : (delta.signExtend 32).signExtend 64 = delta.signExtend 64 := by bv_decide
    rw [ext]
    change site.instruction &&& 0xd000f800 ||| _ = 0xd000f000 ||| _
    rw [opcode]
  simpa only [disp, encoded, callHalfwords] using call

/-- A wide prefix at the last halfword could read the start of the appended BL. -/
def checkedTail (ws : Array Halfword) : Bool :=
  ws[ws.size - 1]?.all fun hw => !isWidePrefix hw

def callAddress (base : Addr32) (count : Nat) : Addr32 := base + BitVec.ofNat 32 (count * 2)

def callDomain (base : Addr32) (count : Nat) : Dom32 := [(base, count * 2), (callAddress base count, 1)]

def callImage (base : Addr32) (ws : Array Halfword) (delta : BitVec 25) : NoCompiler.ISA.Armv7EM.Code :=
  ⟨base, ws ++ callHalfwords delta⟩

theorem offsetOf (base : Addr32) (n : Nat) (fit : n < 2^32) :
    (base + BitVec.ofNat 32 n - base).toNat = n := by
  have h : base + BitVec.ofNat 32 n - base = BitVec.ofNat 32 n := by bv_omega
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem callDomainIn (base : Addr32) (ws : Array Halfword) (st : State) :
    InD (callDomain base ws.size) st ↔ InD (ThumbCanonical.dom base ws) st ∨
      (st.pc = callAddress base ws.size ∧ st.halted = false) := by
  have same : (st.pc - callAddress base ws.size).toNat < 1 ↔ st.pc = callAddress base ws.size := by
    constructor
    · intro h
      have zero : (st.pc - callAddress base ws.size).toNat = 0 := by omega
      have bits : st.pc - callAddress base ws.size = 0 := BitVec.eq_of_toNat_eq zero
      bv_omega
    · intro h
      simp [h]
  simp only [InD, callDomain, ThumbCanonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, same]
  exact ⟨fun ⟨loc, live⟩ => loc.elim (fun h => .inl ⟨h, live⟩) (fun h => .inr ⟨h, live⟩),
    fun h => h.elim (fun ⟨loc, live⟩ => ⟨.inl loc, live⟩) (fun ⟨loc, live⟩ => ⟨.inr loc, live⟩)⟩

private theorem fetch16_append {base pc : Addr32} {ws : Array Halfword} {suffix : Array Halfword}
    (inside : (pc - base).toNat < ws.size * 2) :
    (⟨base, ws⟩ : NoCompiler.ISA.Armv7EM.Code).fetch16 pc = (⟨base, ws ++ suffix⟩ : NoCompiler.ISA.Armv7EM.Code).fetch16 pc := by
  unfold Code.fetch16
  dsimp only
  split
  · rfl
  · split
    · rw [Array.getElem?_append_left (by omega)]
    · rfl

theorem sameInstrAppend {base pc : Addr32} {ws : Array Halfword} {suffix : Array Halfword}
    (fit : ws.size * 2 + 2 < 2^32) (tail : checkedTail ws = true)
    (inside : (ThumbCanonical.dom base ws).mem pc) :
    (⟨base, ws⟩ : NoCompiler.ISA.Armv7EM.Code).instr pc = (⟨base, ws ++ suffix⟩ : NoCompiler.ISA.Armv7EM.Code).instr pc := by
  have valid : (pc - base).toNat < ws.size * 2 := by
    simpa only [ThumbCanonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil,
      Bool.or_false, decide_eq_true_eq] using inside
  unfold NoCompiler.ISA.Armv7EM.Code.instr Code.fetchRaw
  rw [← fetch16_append (suffix := suffix) valid]
  cases heard : (⟨base, ws⟩ : NoCompiler.ISA.Armv7EM.Code).fetch16 pc with
  | none => rfl
  | some hw =>
    by_cases wide : isWidePrefix hw = true
    · simp only [wide, ite_true]
      have dec : (pc - base).toNat % 2 = 0 ∧ ws[(pc - base).toNat / 2]? = some hw := by
        unfold Code.fetch16 at heard
        dsimp only at heard
        split at heard
        · contradiction
        · split at heard
          · exact ⟨by assumption, heard⟩
          · contradiction
      have beforeTail : (pc - base).toNat + 2 < ws.size * 2 := by
        by_cases h : (pc - base).toNat + 2 < ws.size * 2
        · exact h
        · have index : (pc - base).toNat / 2 = ws.size - 1 := by omega
          unfold checkedTail at tail
          rw [index] at dec
          rw [dec.2] at tail
          simp [wide] at tail
      have plus : (pc + 2#32 - base).toNat = (pc - base).toNat + 2 := by
        have same : pc + 2#32 - base = pc - base + 2#32 := by bv_omega
        rw [same, BitVec.toNat_add]
        change ((pc - base).toNat + 2) % 2^32 = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [fetch16_append (suffix := suffix) (by rw [plus]; exact beforeTail)]
    · simp only [ite_eq_right wide]

private theorem terminalInstr {base : Addr32} {ws : Array Halfword} {delta : BitVec 25}
    (fit : ws.size * 2 + 2 < 2^32) (even : (callAddress base ws.size).getLsbD 0 = false)
    (align : delta &&& 1 = 0) :
    (callImage base ws delta).instr (callAddress base ws.size) = some (.bl delta.toInt) := by
  have pos : (callAddress base ws.size - base).toNat = ws.size * 2 := offsetOf base _ (by omega)
  have succ : (callAddress base ws.size + 2#32 - base).toNat = ws.size * 2 + 2 := by
    have same : callAddress base ws.size + 2#32 = base + BitVec.ofNat 32 (ws.size * 2 + 2) := by
      unfold callAddress
      rw [BitVec.ofNat_add]
      bv_omega
    rw [same, offsetOf _ _ fit]
  have even2 : (callAddress base ws.size + 2#32).getLsbD 0 = false := by bv_decide
  have first : (callImage base ws delta).fetch16 (callAddress base ws.size) =
      some (Link.ThumbCall.first delta) := by
    unfold Code.fetch16 callImage callHalfwords halves Link.ThumbCall.first
    dsimp only
    have rem : (ws.size * 2) % 2 = 0 := by omega
    have index : (ws.size * 2) / 2 = ws.size := by omega
    simp only [even, Bool.false_eq_true, ite_false, pos, rem, ite_true, index,
      Array.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have second : (callImage base ws delta).fetch16 (callAddress base ws.size + 2#32) =
      some (Link.ThumbCall.second delta) := by
    unfold Code.fetch16 callImage callHalfwords halves Link.ThumbCall.second
    dsimp only
    have index : (ws.size * 2 + 2) / 2 = ws.size + 1 := by omega
    have rem : (ws.size * 2 + 2) % 2 = 0 := by omega
    simp only [even2, Bool.false_eq_true, ite_false, succ, rem, index, ite_true]
    rw [Array.getElem?_append_right (by omega)]
    have idx : ws.size + 1 - ws.size = 1 := by omega
    rw [idx]
    rfl
  simp only [NoCompiler.ISA.Armv7EM.Code.instr, Code.fetchRaw, first, Link.ThumbCall.wide, ite_true, second,
    Option.bind_some, decodeRaw, Link.ThumbCall.decode delta align]

theorem placedTerminal {prof : Profile} {base target : Addr32}
    {left right : Array Halfword} {delta : BitVec 25} {o : Rel.Obs} {s l r : State}
    (size : left.size = right.size) (fit : left.size * 2 + 2 < 2^32)
    (outsideTarget : ¬ (callDomain base left.size).mem target)
    (evenBase : (-base).getLsbD 0 = false) (evenTarget : target.getLsbD 0 = false)
    (align : delta &&& 1 = 0)
    (reaches : callAddress base left.size + 4 + delta.signExtend 32 = target)
    (entry : s.pc = base) (it : s.itState = 0)
    (prefixL : ThumbCanonical.checkedStarts left = true) (prefixR : ThumbCanonical.checkedStarts right = true)
    (tailL : checkedTail left = true) (tailR : checkedTail right = true)
    (checked : ∀ a b, Rel.Run prof ⟨base, left⟩ (ThumbCanonical.dom base left) s a →
      Rel.Run prof ⟨base, right⟩ (ThumbCanonical.dom base right) s b → o.Eq s a b)
    (runL : Rel.Run prof (callImage base left delta) (callDomain base left.size) s l)
    (runR : Rel.Run prof (callImage base right delta) (callDomain base left.size) s r) :
    o.Eq s l r := by
  have narrow : left.size * 2 < 2^32 := by omega
  have sameDom : ThumbCanonical.dom base left = ThumbCanonical.dom base right := by
    simp [ThumbCanonical.dom, size]
  have outsideBody : ¬ (ThumbCanonical.dom base left).mem (callAddress base left.size) := by
    unfold callAddress
    simp only [ThumbCanonical.dom, Machine.Dom.mem, List.any_cons, List.any_nil,
      Bool.or_false, decide_eq_true_eq, offsetOf _ _ narrow, Nat.lt_irrefl, not_false_eq_true]
  have evenSite : (callAddress base left.size).getLsbD 0 = false := by
    rw [← reaches] at evenTarget
    clear reaches
    bv_decide
  apply Link.ThumbCall.equivThroughCall (callDomainIn base left) outsideBody outsideTarget
    (fun _ hp => sameInstrAppend fit tailL hp)
    (fun _ hp => sameInstrAppend (size ▸ fit) tailR (sameDom ▸ hp))
    (terminalInstr fit evenSite align) (by rw [size]; exact terminalInstr (size ▸ fit) (size ▸ evenSite) align)
    reaches evenTarget
    (fun _ run => ThumbCanonical.keepsClearIT evenBase prefixL entry it run)
    (fun _ run => ThumbCanonical.keepsClearIT evenBase prefixR entry it (sameDom ▸ run))
    _ runL runR
  intro a b ranL ranR
  exact checked a b ranL (sameDom ▸ ranR)

end NoCompiler.Deployment.Binding.ThumbCall
