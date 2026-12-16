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

end NoCompiler.Deployment.Binding.RV64Placement
