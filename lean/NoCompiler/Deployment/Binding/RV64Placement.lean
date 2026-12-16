import NoCompiler.Deployment.Binding.ObjectCode
import NoCompiler.ISA.RV64.Model.Mixed.Relocate

/-! Reuse a canonical RV64 relational proof for relocatable integer/RVC regions. -/
namespace NoCompiler.Deployment.Binding.RV64Placement

open NoCompiler NoCompiler.ISA.RV64.Mixed

/-- A byte-identical image fetches the same instruction at the same section
    offset. Bounding both natural addresses rules out wrapping the code range. -/
theorem fetchAtOffset (bytes : Array Byte) (left right : Word) (offset : Nat)
    (leftFits : left.toNat + offset < 2^64) (rightFits : right.toNat + offset < 2^64)
    (sameParity : left.toNat % 2 = right.toNat % 2) :
    (Image.mk left bytes).fetch (left + BitVec.ofNat 64 offset) =
      (Image.mk right bytes).fetch (right + BitVec.ofNat 64 offset) := by
  have leftOffset : (left + BitVec.ofNat 64 offset).toNat = left.toNat + offset := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have rightOffset : (right + BitVec.ofNat 64 offset).toNat = right.toNat + offset := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have leftOrder : ¬ left + BitVec.ofNat 64 offset < left := by
    rw [BitVec.lt_def, leftOffset]
    omega
  have rightOrder : ¬ right + BitVec.ofNat 64 offset < right := by
    rw [BitVec.lt_def, rightOffset]
    omega
  have sameAlignment :
      aligned (left + BitVec.ofNat 64 offset) 2 ↔
        aligned (right + BitVec.ofNat 64 offset) 2 := by
    simp only [aligned, leftOffset, rightOffset, Nat.add_mod _ offset 2]
    rw [sameParity]
  have leftIndex : (left + BitVec.ofNat 64 offset - left).toNat = offset := by
    have small : offset < 2^64 := by omega
    have cancel : (left + BitVec.ofNat 64 offset - left) = BitVec.ofNat 64 offset := by bv_omega
    rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have rightIndex : (right + BitVec.ofNat 64 offset - right).toNat = offset := by
    have small : offset < 2^64 := by omega
    have cancel : (right + BitVec.ofNat 64 offset - right) = BitVec.ofNat 64 offset := by bv_omega
    rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  simp only [Image.fetch, leftOrder, rightOrder, decide_false, Bool.or_false,
    leftIndex, rightIndex]
  by_cases h : aligned (left + BitVec.ofNat 64 offset) 2
  · simp [h, sameAlignment.mp h]
  · have hRight : ¬ aligned (right + BitVec.ofNat 64 offset) 2 := fun hr => h (sameAlignment.mpr hr)
    simp [h, hRight]

/-- Transfer a finished run when instruction fetch and the region boundary
    agree after shifting the PC. The instruction predicate excludes absolute
    transfers and instructions that expose the PC to the caller. -/
theorem rebaseRun {original target : Image} {perm : Perm}
    {insideOriginal insideTarget : Word → Prop} {s t : State}
    (delta : Word) (alignedDelta : aligned delta 2)
    (inside : ∀ pc, insideOriginal pc ↔ insideTarget (pc + delta))
    (fetch : ∀ pc raw, insideOriginal pc → original.fetch pc = some raw →
      target.fetch (pc + delta) = some raw)
    (positionIndependent : ∀ pc raw op, insideOriginal pc →
      original.fetch pc = some raw → decodeFetched raw = some op →
      op.relocatesPc = true)
    (run : Core.Run (Step original perm) (fun u => insideOriginal u.integer.pc) s t) :
    Core.Run (Step target perm) (fun u => insideTarget u.integer.pc)
      (shiftMixedPc delta s) (shiftMixedPc delta t) := by
  induction run with
  | done outside => exact .done (fun active => outside ((inside _).mpr active))
  | step active advance _ later =>
    refine .step ((inside _).mp active) ?_ later
    exact Step.relocatePc delta alignedDelta
      (fun raw found => fetch _ raw active found)
      (fun raw op found decoded => positionIndependent _ raw op active found decoded) advance

/-- Lift a checked canonical equivalence to a placement by transporting concrete
    runs back to the canonical PCs. Entry and observation predicates move with PCs. -/
theorem checkedAtPlacement {canonicalL canonicalR placedL placedR : Image}
    {canonicalInL canonicalInR placedInL placedInR : Word → Prop}
    {pre : State → Prop} {obs : State → State → State → Prop}
    (delta : Word) (alignedDelta : aligned (-delta) 2)
    (leftDomain : ∀ q, placedInL q ↔ canonicalInL (q + -delta))
    (rightDomain : ∀ q, placedInR q ↔ canonicalInR (q + -delta))
    (leftFetch : ∀ q raw, placedInL q → placedL.fetch q = some raw →
      canonicalL.fetch (q + -delta) = some raw)
    (rightFetch : ∀ q raw, placedInR q → placedR.fetch q = some raw →
      canonicalR.fetch (q + -delta) = some raw)
    (leftPositionIndependent : ∀ q raw op, placedInL q → placedL.fetch q = some raw →
      decodeFetched raw = some op → op.relocatesPc = true)
    (rightPositionIndependent : ∀ q raw op, placedInR q → placedR.fetch q = some raw →
      decodeFetched raw = some op → op.relocatesPc = true)
    (checked : Core.PartialEquiv (Step canonicalL .top) (fun u => canonicalInL u.integer.pc)
      (Step canonicalR .top) (fun u => canonicalInR u.integer.pc) id id pre obs) :
    Core.PartialEquiv (Step placedL .top) (fun u => placedInL u.integer.pc)
      (Step placedR .top) (fun u => placedInR u.integer.pc) id id
      (fun s => pre (shiftMixedPc (-delta) s))
      (fun s l r => obs (shiftMixedPc (-delta) s)
        (shiftMixedPc (-delta) l) (shiftMixedPc (-delta) r)) := by
  intro s l r hs hl hr
  exact checked _ _ _ hs
    (rebaseRun (-delta) alignedDelta leftDomain leftFetch leftPositionIndependent hl)
    (rebaseRun (-delta) alignedDelta rightDomain rightFetch rightPositionIndependent hr)

/-- The image range, expressed independently of its absolute placement. -/
def inside (base : Word) (bytes : Array Byte) (pc : Word) : Prop :=
  (pc - base).toNat < bytes.size

/-- Check the PC-transport requirement at every potential instruction start.
    Failed fetches and decodes cannot occur in a finished execution step. -/
def positionIndependent (bytes : Array Byte) : Bool :=
  (List.range bytes.size).all fun offset =>
    match (Image.mk 0 bytes).fetch (BitVec.ofNat 64 offset) >>= decodeFetched with
    | some op => op.relocatesPc
    | none => true

/-- Fetch a placed instruction through its zero-based section offset. -/
theorem canonicalFetch (base : Word) (bytes : Array Byte)
    (alignedBase : aligned base 2) (fits : base.toNat + bytes.size ≤ 2^64)
    (q : Word) (active : inside base bytes q) :
    (Image.mk base bytes).fetch q = (Image.mk 0 bytes).fetch (q + -base) := by
  have sub : q + -base = q - base := by bv_omega
  let off := (q - base).toNat
  have hsize : off < bytes.size := active
  have hloc : BitVec.ofNat 64 off = q - base := by
    change BitVec.ofNat 64 (q - base).toNat = q - base
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl : base + BitVec.ofNat 64 off = q := by rw [hloc]; bv_omega
  have hr : 0 + BitVec.ofNat 64 off = q + -base := by rw [hloc, sub]; simp
  have leftFits : base.toNat + off < 2^64 := by omega
  have rightFits : (0 : Word).toNat + off < 2^64 := by simp; omega
  have parity : base.toNat % 2 = (0 : Word).toNat % 2 := by simpa [aligned] using alignedBase
  simpa only [hl, hr] using fetchAtOffset bytes base 0 off leftFits rightFits parity

private theorem transportFacts (base : Word) (bytes : Array Byte)
    (alignedBase : aligned base 2) (fits : base.toNat + bytes.size ≤ 2^64)
    (safe : positionIndependent bytes = true) :
    (∀ q, inside base bytes q ↔ inside 0 bytes (q + -base)) ∧
    (∀ q raw, inside base bytes q → (Image.mk base bytes).fetch q = some raw →
      (Image.mk 0 bytes).fetch (q + -base) = some raw) ∧
    (∀ q raw op, inside base bytes q → (Image.mk base bytes).fetch q = some raw →
      decodeFetched raw = some op → op.relocatesPc = true) := by
  have sub (q : Word) : q + -base = q - base := by bv_omega
  refine ⟨fun q => ?_, fun q raw active found => (canonicalFetch base bytes alignedBase fits q active).symm.trans found, ?_⟩
  · simp [inside, sub, -BitVec.toNat_sub]
  · intro q raw op active fetched decoded
    have h := List.all_eq_true.mp safe (q - base).toNat (List.mem_range.mpr active)
    have normal : (Image.mk 0 bytes).fetch (BitVec.ofNat 64 (q - base).toNat) = some raw := by
      rw [BitVec.ofNat_toNat, ← sub]
      exact (canonicalFetch base bytes alignedBase fits q active).symm.trans fetched
    change (match (Image.mk 0 bytes).fetch (BitVec.ofNat 64 (q - base).toNat) >>= decodeFetched with
      | some i => i.relocatesPc
      | none => true) = true at h
    rw [normal] at h
    change (match decodeFetched raw with
      | some i => i.relocatesPc
      | none => true) = true at h
    simpa only [decoded] using h

/-- Move a checked position-independent run back to its canonical image. -/
theorem runAtZero (base : Word) (bytes : Array Byte)
    (alignedBase : aligned base 2) (alignedNeg : aligned (-base) 2)
    (fits : base.toNat + bytes.size ≤ 2^64) (safe : positionIndependent bytes = true)
    {s t : State}
    (run : Core.Run (Step ⟨base, bytes⟩ .top) (fun u => inside base bytes u.integer.pc) s t) :
    Core.Run (Step ⟨0, bytes⟩ .top) (fun u => inside 0 bytes u.integer.pc)
      (shiftMixedPc (-base) s) (shiftMixedPc (-base) t) := by
  obtain ⟨domain, fetch, known⟩ := transportFacts base bytes alignedBase fits safe
  exact rebaseRun (-base) alignedNeg domain fetch known run

/-- Lift a canonical certificate over byte arrays to any aligned placement
    where both arrays fit. The instruction checks are independent of placement
    and can be discharged by evaluating the concrete objects' bytes. -/
theorem checkedBytesAtPlacement (base : Word) (left right : Array Byte)
    (alignedBase : aligned base 2) (alignedNeg : aligned (-base) 2)
    (fitsL : base.toNat + left.size ≤ 2^64) (fitsR : base.toNat + right.size ≤ 2^64)
    (safeL : positionIndependent left = true) (safeR : positionIndependent right = true)
    {pre : State → Prop} {obs : State → State → State → Prop}
    (checked : Core.PartialEquiv (Step ⟨0, left⟩ .top) (fun s => inside 0 left s.integer.pc)
      (Step ⟨0, right⟩ .top) (fun s => inside 0 right s.integer.pc) id id pre obs) :
    Core.PartialEquiv (Step ⟨base, left⟩ .top) (fun s => inside base left s.integer.pc)
      (Step ⟨base, right⟩ .top) (fun s => inside base right s.integer.pc) id id
      (fun s => pre (shiftMixedPc (-base) s))
      (fun s l r => obs (shiftMixedPc (-base) s)
        (shiftMixedPc (-base) l) (shiftMixedPc (-base) r)) := by
  obtain ⟨inL, fetchL, posL⟩ := transportFacts base left alignedBase fitsL safeL
  obtain ⟨inR, fetchR, posR⟩ := transportFacts base right alignedBase fitsR safeR
  exact checkedAtPlacement base alignedNeg inL inR fetchL fetchR posL posR checked

end NoCompiler.Deployment.Binding.RV64Placement
