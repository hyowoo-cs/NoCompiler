import NoCompiler.Deployment.Link.Relocatable
import NoCompiler.ISA.AArch64.Model.Lemmas
import NoCompiler.ISA.AArch64.Rel.Spec
import NoCompiler.ISA.AArch64.Rel.Link
import Std.Tactic.BVDecide

/-! The AArch64 CALL26 binding at a chosen symbol address. A prefix proof can
    carry its observations through the call instruction up to callee entry. -/
namespace NoCompiler.Deployment.Link.AArch64Call
open Relocatable
open NoCompiler.ISA.AArch64

/-- A signed, word-aligned CALL26 displacement reaches the requested address. -/
theorem decodeCall26 (delta : BitVec 28) (align : delta &&& 3 = 0) :
    Arm64.decode (patchWord .a64Call26 0x94000000 (delta.signExtend 64)) =
      some (.bl (delta.signExtend 64)) := by
  let imm := (delta.setWidth 32 >>> 2) &&& 0x03ffffff
  let word := 0x94000000#32 ||| imm
  have bits : patchWord .a64Call26 0x94000000 (delta.signExtend 64) = word := by
    change 0x94000000#32 ||| (((delta.signExtend 64).setWidth 32 >>> 2) &&& 0x03ffffff) = word
    dsimp [word, imm]
    bv_decide
  rw [bits]
  unfold Arm64.decode
  have nop : (word == 0xd503201f#32) = false := by dsimp [word, imm]; bv_decide
  have svc : (word &&& 0xffe0001f#32 == 0xd4000001#32) = false := by dsimp [word, imm]; bv_decide
  have brk : (word &&& 0xffe0001f#32 == 0xd4200000#32) = false := by dsimp [word, imm]; bv_decide
  have hint : (word &&& 0xfffff01f#32 == 0xd503201f#32) = false := by dsimp [word, imm]; bv_decide
  have udf : (word &&& 0xffff0000#32 == 0#32) = false := by dsimp [word, imm]; bv_decide
  have zva : (word &&& 0xffffffe0#32 == 0xd50b7420#32) = false := by dsimp [word, imm]; bv_decide
  have adr : (word &&& 0x1f000000#32 == 0x10000000#32) = false := by dsimp [word, imm]; bv_decide
  have add : (word &&& 0x1f800000#32 == 0x11000000#32) = false := by dsimp [word, imm]; bv_decide
  have logic : (word &&& 0x1f800000#32 == 0x12000000#32) = false := by dsimp [word, imm]; bv_decide
  have wide : (word &&& 0x1f800000#32 == 0x12800000#32) = false := by dsimp [word, imm]; bv_decide
  have bf : (word &&& 0x1f800000#32 == 0x13000000#32) = false := by dsimp [word, imm]; bv_decide
  have extr : (word &&& 0x7f800000#32 == 0x13800000#32) = false := by dsimp [word, imm]; bv_decide
  have bl : (word &&& 0x7c000000#32 == 0x14000000#32) = true := by dsimp [word, imm]; bv_decide
  have link : word.getLsbD 31 = true := by dsimp [word, imm]; bv_decide
  simp only [nop, svc, brk, hint, udf, Bool.false_and, zva, adr, add, logic, wide, bf, extr,
    bl, link, Bool.false_eq_true, ite_false, ite_true]
  apply congrArg (fun off => some (.bl off : Arm64.Instr))
  dsimp [word, imm]
  bv_decide

/-- The linked call updates X30 and transfers to the actual linker-chosen target. -/
theorem execCall26 (s : Arm64.State) (target : BitVec 64)
    (delta : BitVec 28) (align : delta &&& 3 = 0)
    (reach : s.pc + delta.signExtend 64 = target) :
    ∃ i, Arm64.decode (patchWord .a64Call26 0x94000000 (delta.signExtend 64)) = some i ∧
      NoCompiler.ISA.AArch64.exec i s =
        (s.writeReg64 Arm64.Reg.lr (s.pc + 4)).setPC target := by
  refine ⟨.bl (delta.signExtend 64), decodeCall26 delta align, ?_⟩
  rw [← reach]
  rfl

/-- Perform the authenticated call instruction without making assumptions about the callee. -/
theorem stepCall26 (code : Code) (permission : Perm) (s : Arm64.State)
    (target : BitVec 64) (delta : BitVec 28) (align : delta &&& 3 = 0)
    (reach : s.pc + delta.signExtend 64 = target) (running : s.status = .Running)
    (fetch : code.fetch s.pc = some (patchWord .a64Call26 0x94000000 (delta.signExtend 64))) :
    Step code permission s ((s.writeReg64 Arm64.Reg.lr (s.pc + 4)).setPC target) := by
  obtain ⟨i, decoded, executed⟩ := execCall26 s target delta align reach
  have hi : i = .bl (delta.signExtend 64) :=
    Option.some.inj (decoded.symm.trans (decodeCall26 delta align))
  have atPc : instrAt code s.pc = some i := by
    unfold instrAt
    rw [fetch]
    exact decoded
  have valid : InstrOk permission i s := by
    rw [hi]
    exact True.intro
  have live : (exec i s).status = .Running := by
    rw [executed]
    exact running
  exact executed ▸ Step.exec running atPc valid live

private def callResult (s : Arm64.State) (target : Word) : Arm64.State :=
  (s.writeReg64 Arm64.Reg.lr (s.pc + 4)).setPC target

private theorem callResult_equiv {o : Rel.Obs} {initial left right : Arm64.State} {target : Word}
    (equiv : o.Eq initial left right) : o.Eq initial (callResult left target) (callResult right target) := by
  obtain ⟨pc, status, registers, bytes⟩ := equiv
  refine ⟨rfl, status, ?_, bytes⟩
  intro regId member
  change reg (left.writeReg64 Arm64.Reg.lr (left.pc + 4)) regId =
    reg (right.writeReg64 Arm64.Reg.lr (right.pc + 4)) regId
  have lr : Typed.gpr? Arm64.Reg.lr = some Reg.x30 := rfl
  rw [reg_writeReg64 lr, reg_writeReg64 lr, pc]
  by_cases h : regId = Reg.x30
  · simp [h]
  · simpa only [ite_eq_right h] using registers regId member

private theorem stepCall26_unique {code : Code} {s r : Arm64.State}
    (delta : BitVec 28) (align : delta &&& 3 = 0)
    (fetch : code.fetch s.pc = some (patchWord .a64Call26 0x94000000 (delta.signExtend 64)))
    (step : Step code Perm.top s r) :
    r = callResult s (s.pc + delta.signExtend 64) := by
  have known : instrAt code s.pc = some (.bl (delta.signExtend 64)) := by
    unfold instrAt
    rw [fetch]
    exact decodeCall26 delta align
  cases step with
  | exec _ atPc _ _ =>
    rw [known] at atPc
    cases atPc
    rfl
  | ext _ atPc _ _ =>
    unfold extAt decodeAll at atPc
    simp only [fetch, Option.bind_some, decodeCall26 delta align] at atPc
    contradiction
  | svc _ atPc _ _ =>
    rw [known] at atPc
    cases Option.some.inj atPc

/-- Split every finished run at a terminal relocated call. Earlier exits are
    also represented by the prefix run and retain their original result. -/
theorem splitCallRun {body image : Code} {bodyDom imageDom : Dom}
    {site target : Word} {delta : BitVec 28} {s result : Arm64.State}
    (domain : ∀ st, InD imageDom st ↔ InD bodyDom st ∨ (st.pc = site ∧ st.status = .Running))
    (outsideBody : ¬ bodyDom.mem site) (outsideTarget : ¬ imageDom.mem target)
    (same : ∀ pc, bodyDom.mem pc → body.fetch pc = image.fetch pc)
    (fetch : image.fetch site = some (patchWord .a64Call26 0x94000000 (delta.signExtend 64)))
    (align : delta &&& 3 = 0) (reaches : site + delta.signExtend 64 = target)
    (run : Rel.Run image imageDom s result) :
    ∃ middle, Rel.Run body bodyDom s middle ∧
      result = if middle.pc = site ∧ middle.status = .Running then callResult middle target else middle := by
  induction run with
  | done h =>
    have bodyOut := fun hb => h ((domain _).mpr (.inl hb))
    have notCall := fun hc => h ((domain _).mpr (.inr hc))
    exact ⟨_, .done bodyOut, by rw [ite_eq_right notCall]⟩
  | @step a b c inside step rest ih =>
    rcases (domain a).mp inside with bodyIn | call
    · obtain ⟨mid, ran, result⟩ := ih
      exact ⟨mid, .step bodyIn ((Rel.step_iff_of_same_fetch (same _ bodyIn.1)).mpr step) ran, result⟩
    · have fetched := call.1 ▸ fetch
      have targetEq : a.pc + delta.signExtend 64 = target := call.1 ▸ reaches
      have effect := stepCall26_unique delta align fetched step
      rw [targetEq] at effect
      have outside : ¬ InD imageDom b := by
        intro h
        have hb := h.1
        rw [effect] at hb
        exact outsideTarget hb
      have after : b = c := by
        cases rest with
        | done => rfl
        | step active => exact (outside active).elim
      refine ⟨a, .done ?_, ?_⟩
      · intro hb
        exact outsideBody (call.1 ▸ hb.1)
      · rw [ite_eq_left call]
        exact after.symm.trans effect

/-- A proven prefix remains equivalent through a terminal external call for every
    word-aligned displacement that can be encoded by CALL26. -/
theorem equivThroughCall {leftBody rightBody leftImage rightImage : Code}
    {bodyDom imageDom : Dom} {site target : Word} {delta : BitVec 28}
    {o : Rel.Obs} {s left right : Arm64.State}
    (domain : ∀ st, InD imageDom st ↔ InD bodyDom st ∨ (st.pc = site ∧ st.status = .Running))
    (outsideBody : ¬ bodyDom.mem site) (outsideTarget : ¬ imageDom.mem target)
    (leftSame : ∀ pc, bodyDom.mem pc → leftBody.fetch pc = leftImage.fetch pc)
    (rightSame : ∀ pc, bodyDom.mem pc → rightBody.fetch pc = rightImage.fetch pc)
    (fetchL : leftImage.fetch site = some (patchWord .a64Call26 0x94000000 (delta.signExtend 64)))
    (fetchR : rightImage.fetch site = some (patchWord .a64Call26 0x94000000 (delta.signExtend 64)))
    (align : delta &&& 3 = 0) (reaches : site + delta.signExtend 64 = target)
    (checked : ∀ l r, Rel.Run leftBody bodyDom s l → Rel.Run rightBody bodyDom s r → o.Eq s l r)
    (runL : Rel.Run leftImage imageDom s left) (runR : Rel.Run rightImage imageDom s right) :
    o.Eq s left right := by
  obtain ⟨l, lRun, lResult⟩ :=
    splitCallRun domain outsideBody outsideTarget leftSame fetchL align reaches runL
  obtain ⟨r, rRun, rResult⟩ :=
    splitCallRun domain outsideBody outsideTarget rightSame fetchR align reaches runR
  have equiv := checked l r lRun rRun
  have sameCall : (l.pc = site ∧ l.status = .Running) ↔ (r.pc = site ∧ r.status = .Running) := by
    rw [equiv.1, equiv.2.1]
  by_cases call : l.pc = site ∧ l.status = .Running
  · rw [lResult, rResult, ite_eq_left call, ite_eq_left (sameCall.mp call)]
    exact callResult_equiv equiv
  · rw [lResult, rResult, ite_eq_right call, ite_eq_right (fun h => call (sameCall.mpr h))]
    exact equiv

end NoCompiler.Deployment.Link.AArch64Call
