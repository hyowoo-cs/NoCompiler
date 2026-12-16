import NoCompiler.Deployment.Binding.RV64MixedBlock

/-! Prove a mixed-width leaf by replaying its straight-line integer body and
checking the single ordinary or compressed ABI return. -/
namespace NoCompiler.Deployment.Binding.RV64MixedLeaf

open NoCompiler NoCompiler.ISA.RV64.Mixed
open NoCompiler.Deployment.Binding.RV64Placement (inside canonicalFetch)
open NoCompiler.Deployment.Binding.RV64MixedBlock (RunAt Equivalent)

def returnOp : Operation := .integer (.jalr 0 Reg.ra 0)

def returnPc (s : State) : Word := s.integer.reg Reg.ra &&& ~~~1

private local instance (base : Word) (bytes : Array Byte) (pc : Word) :
    Decidable (inside base bytes pc) :=
  inferInstanceAs (Decidable ((pc-base).toNat < bytes.size))

/-- The full image agrees with the replayed body wherever the body can fetch.
    Its only trailing instruction is a decoded x1 return. -/
def checkedTail (body whole : Array Byte) : Bool :=
  let short : Image := ⟨0, body⟩
  let full : Image := ⟨0, whole⟩
  decide (body.size < whole.size) &&
    (List.range body.size).all (fun k => short.fetch (BitVec.ofNat 64 k) == full.fetch (BitVec.ofNat 64 k)) &&
    (match full.fetch (BitVec.ofNat 64 body.size) with
     | some raw => decodeFetched raw == some returnOp &&
         body.size + raw.1.bytes.toNat == whole.size
     | none => false)

private theorem fetchBody {base q : Word} {body whole : Array Byte}
    (align : aligned base 2) (fits : base.toNat + whole.size ≤ 2^64)
    (smaller : body.size < whole.size)
    (bytesAgree : ∀ k, k < body.size →
      (Image.mk 0 body).fetch (BitVec.ofNat 64 k) = (Image.mk 0 whole).fetch (BitVec.ofNat 64 k))
    (active : inside base body q) :
    (Image.mk base body).fetch q = (Image.mk base whole).fetch q := by
  have shortFits : base.toNat + body.size ≤ 2^64 := by omega
  have wider : inside base whole q := Nat.lt_trans active smaller
  have index : BitVec.ofNat 64 (q-base).toNat = q + -base := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  rw [canonicalFetch base body align shortFits q active, canonicalFetch base whole align fits q wider]
  simpa only [index] using bytesAgree (q-base).toNat active

private theorem bodyRun {base : Word} {body whole : Array Byte} {s t : State}
    (smaller : body.size < whole.size)
    (bytesAgree : ∀ q, inside base body q →
      (Image.mk base body).fetch q = (Image.mk base whole).fetch q)
    (run : RunAt base whole s t) :
    ∃ b, RunAt base body s b ∧ RunAt base whole b t := by
  induction run with
  | done dead =>
    exact ⟨_, .done (fun active => dead (Nat.lt_trans active smaller)), .done dead⟩
  | @step s u t active advance later ih =>
    by_cases inBody : inside base body s.integer.pc
    · obtain ⟨b, path, tail⟩ := ih
      have step : Step ⟨base, body⟩ .top s u := by
        cases advance with
        | exec fetch dec live permitted effect =>
          exact .exec ((bytesAgree _ inBody).trans fetch) dec live permitted effect
      exact ⟨b, .step inBody step path, tail⟩
    · exact ⟨s, .done inBody, .step active advance later⟩

private theorem returnStep {base : Word} {bytes : Array Byte} {s t : State} {raw : Width × BitVec 32}
    (fetched : (Image.mk base bytes).fetch s.integer.pc = some raw)
    (decoded : decodeFetched raw = some returnOp) (one : Step ⟨base, bytes⟩ .top s t) :
    t = { s with integer := s.integer.setPc (returnPc s) } := by
  cases one with
  | exec read op _ _ executed =>
    cases Option.some.inj (read.symm.trans fetched)
    cases Option.some.inj (op.symm.trans decoded)
    simp only [returnOp, exec, execInteger] at executed
    simp [NoCompiler.ISA.RV64.State.setReg] at executed
    exact executed.2.symm

private theorem splitLeaf {base : Word} {body whole : Array Byte}
    (align : aligned base 2) (alignNeg : aligned (-base) 2)
    (fits : base.toNat + whole.size ≤ 2^64) (tailOK : checkedTail body whole = true)
    (safe : RV64Placement.positionIndependent body = true)
    (bodyOK : RV64MixedBlock.checked body = true) (kept : RV64MixedBlock.preservesLink body = true)
    {s t : State} (entry : s.integer.pc = base) (live : s.integer.exit = none)
    (outside : ¬ inside base whole (returnPc s))
    (run : RunAt base whole s t) :
    ∃ b, RunAt base body s b ∧ t = { b with integer := b.integer.setPc (returnPc b) } := by
  simp only [checkedTail, Bool.and_eq_true, decide_eq_true_eq] at tailOK
  obtain ⟨⟨smaller, agreement⟩, encoding⟩ := tailOK
  have agrees (q : Word) (active : inside base body q) :
      (Image.mk base body).fetch q = (Image.mk base whole).fetch q :=
    fetchBody align fits smaller (fun k hk => beq_iff_eq.mp
      (List.all_eq_true.mp agreement k (List.mem_range.mpr hk))) active
  obtain ⟨b, ranBody, ranTail⟩ := bodyRun smaller agrees run
  have fitsBody : base.toNat + body.size ≤ 2^64 := by omega
  obtain ⟨stop, link, _⟩ :=
    RV64MixedBlock.placedLink base align alignNeg fitsBody safe bodyOK kept entry live ranBody
  have restPc : b.integer.pc + -base = BitVec.ofNat 64 body.size := by rw [stop]; bv_omega
  have inFull : inside base whole b.integer.pc := by
    have offset : b.integer.pc-base = BitVec.ofNat 64 body.size := by rw [stop]; bv_omega
    have small : body.size < 2^64 := by omega
    simpa [inside, offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using smaller
  split at encoding
  · rename_i raw decodedWord
    have readPlaced := canonicalFetch base whole align fits b.integer.pc inFull
    rw [restPc, decodedWord] at readPlaced
    cases ranTail with
    | done stop => exact False.elim (stop inFull)
    | @step _ next _ _ tick rest =>
      have decoded := beq_iff_eq.mp (Bool.and_eq_true_iff.mp encoding).1
      have endpoint := returnStep readPlaced decoded tick
      have localReturn : returnPc b = returnPc s := by simp [returnPc, link]
      have closed : ¬ inside base whole ({b with integer := b.integer.setPc (returnPc b)} : State).integer.pc := by
        change ¬ inside base whole (returnPc b)
        rw [localReturn]
        exact outside
      obtain ⟨_, numbered⟩ := Core.Run.toN rest
      have stopped : ¬ inside base whole next.integer.pc := fun active => closed (endpoint ▸ active)
      have equality := Core.Run.N.final numbered stopped
      exact ⟨b, ranBody, equality.trans endpoint⟩
  · contradiction

/-- Entire mixed-width leaf functions, with the caller's unshifted return PC.
    The outgoing address must lie outside each patched image. -/
theorem placed (base : Word) {left right bodyL bodyR : Array Byte}
    (align : aligned base 2) (alignNeg : aligned (-base) 2)
    (fitsL : base.toNat + left.size ≤ 2^64) (fitsR : base.toNat + right.size ≤ 2^64)
    (safeL : RV64Placement.positionIndependent bodyL = true)
    (safeR : RV64Placement.positionIndependent bodyR = true)
    (okL : RV64MixedBlock.checked bodyL = true) (okR : RV64MixedBlock.checked bodyR = true)
    (effects : RV64MixedBlock.equalEffects bodyL bodyR = true)
    (keptL : RV64MixedBlock.preservesLink bodyL = true)
    (keptR : RV64MixedBlock.preservesLink bodyR = true)
    (tailL : checkedTail bodyL left = true) (tailR : checkedTail bodyR right = true)
    (s l r : State) (entry : s.integer.pc = base) (live : s.integer.exit = none)
    (outsideL : ¬ inside base left (returnPc s)) (outsideR : ¬ inside base right (returnPc s))
    (hl : RunAt base left s l) (hr : RunAt base right s r) : Equivalent l r := by
  obtain ⟨bl, runL, eqL⟩ := splitLeaf align alignNeg fitsL tailL safeL okL keptL entry live outsideL hl
  obtain ⟨br, runR, eqR⟩ := splitLeaf align alignNeg fitsR tailR safeR okR keptR entry live outsideR hr
  have sizeL : bodyL.size < left.size := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tailL).1).1
  have sizeR : bodyR.size < right.size := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tailR).1).1
  have roomL : base.toNat + bodyL.size ≤ 2^64 := by omega
  have roomR : base.toNat + bodyR.size ≤ 2^64 := by omega
  obtain ⟨_, exited, trace, regs, mem, fp, fcsr, resv⟩ :=
    RV64MixedBlock.placed base align alignNeg roomL roomR safeL safeR okL okR effects s bl br entry live runL runR
  subst l
  subst r
  exact ⟨by simp [returnPc, regs], exited, trace, regs, mem, fp, fcsr, resv⟩

end NoCompiler.Deployment.Binding.RV64MixedLeaf
