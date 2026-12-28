import NoCompiler.Machine.Memory.Frame
import NoCompiler.Machine.Memory.Permission
import NoCompiler.ISA.Armv7EM.Model.Adequacy
import NoCompiler.Core.Equiv

/-! Thumb frame proofs for caller permissions, bounded writes and first-exit runs. -/
namespace NoCompiler.ISA.Armv7EM

export NoCompiler.Machine (coversBytes)

/-- Check all four bytes, including unaligned words and modular address wrap. -/
def separatesWords (P : Perm32) (words : List Addr32) : Bool :=
  Machine.separatesBytes P.wr words 4

theorem Frame.word {P : Perm32} {m m' : Addr32 → Byte} {words : List Addr32} {a : Addr32}
    (frame : Frame P m m') (sep : separatesWords P words = true) (ha : a ∈ words) :
    read32 m' a = read32 m a := by
  simp only [separatesWords, Machine.separatesBytes, List.all_eq_true, List.mem_range, decide_eq_true_eq] at sep
  refine congrArg (BitVec.ofNat 32) (readLE_congr fun j hj => frame _ ?_)
  rintro ⟨r, hr, hit⟩
  exact Nat.not_lt.mpr (sep a ha j hj r hr) hit

variable {prof : Profile} {c : Code} {P Q : Perm32} {D : Dom32} {s t : State} {i : Instr}
    {m m' m'' : Addr32 → Byte}

/-- The run can use the caller's permissions. Permissions guard a step but
do not affect the resulting state. The image and profile must agree. -/
theorem execP_run_post {post : State → Prop}
    (safe : ExecP prof c Q D post s) (run : Core.Run (Step prof c P) (InD D) s t) :
    post t :=
  Core.ExecP.run_all (fun _ _ _ a b => a.restrict b) safe t run

theorem run_frame (run : Core.Run (Step prof c P) (InD D) s t) : Frame P s.mem t.mem := by
  induction run with
  | done => exact fun _ _ => rfl
  | step _ st _ ih => exact fun x h => (ih x h).trans (st.frame x h)

theorem VerifiedImgFP.run_post {α : Type} {entry : Addr32} {sp : Spec α} {a : α}
    (verified : VerifiedImgFP prof c D entry sp)
    (he : Entry D entry s) (hp : sp.pre a s) (protectedCode : Protected c (sp.perm a s))
    (run : Core.Run (Step prof c P) (InD D) s t) :
    sp.Done a s t ∧ Frame (sp.perm a s) s.mem t.mem :=
  execP_run_post (verified a s he hp protectedCode) run

/-- Derive a smaller write frame without changing the caller's read permissions. -/
theorem Step.frame_of_writes (step : Step prof c P s t)
    (hi : c.instr s.pc = some i)
    (ok : ∀ {a n}, access prof i s = .wr a n → coversBytes Q.wr a n = true) :
    Frame Q s.mem t.mem := by
  cases step with
  | exec live inst allowed he =>
    cases Option.some.inj (hi.symm.trans inst)
    let R : Perm32 := ⟨P.rd ++ P.wr,Q.wr⟩
    have safe : InstrOk prof R i s := by
      unfold InstrOk at allowed ⊢
      cases ha : access prof i s <;> rw [ha] at allowed
      · contradiction
      · trivial
      · intro j hj
        obtain ⟨r,hr,hm⟩ := allowed j hj
        exact ⟨r,List.mem_append_left _ hr,hm⟩
      · have hw := ok ha
        simp only [coversBytes,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq] at hw
        exact hw
    exact (Step.exec live hi safe he).frame

/-- A local invariant bounds writes along any first-exit execution, including
loops and summarized calls. The invariant need only hold inside the domain. -/
theorem run_frame_of_invariant {step : State → State → Prop} {inside : State → Prop}
    {inv : State → Prop} (run : Core.Run step inside s t) (init : inv s)
    (advance : ∀ {u v}, inside u → inv u → step u v →
      Frame Q u.mem v.mem ∧ (inside v → inv v)) : Frame Q s.mem t.mem := by
  have start : inside s → inv s := fun _ => init
  clear init
  induction run with
  | done => exact fun _ _ => rfl
  | step h st _ ih =>
    obtain ⟨fr,next⟩ := advance h (start h) st
    exact fun x hx => (ih next x hx).trans (fr x hx)

theorem Step.exec_of_instr (st : Step prof c P s t) (op : c.instr s.pc = some i) :
    Armv7EM.exec prof i s = some t := by
  cases st with
  | exec _ hi _ he =>
    cases Option.some.inj (op.symm.trans hi)
    exact he

theorem Frame.trans (first : Frame P m m') (second : Frame P m' m'') : Frame P m m'' :=
  Machine.MemoryFrameOn.trans (writes := P.writable) first second

theorem Frame.weaken (fr : Frame P m m') (incl : ∀ x, P.writable x → Q.writable x) :
    Frame Q m m' := Machine.MemoryFrameOn.weaken fr incl

/-- A buffer starting at an argument, with modular byte offsets. -/
def bufferFrame (dst size : Word32) : Perm32 := ⟨[],[⟨dst,size.toNat⟩]⟩
/-- The first n bytes of a modular buffer have a common value. -/
def Filled (m : Addr32 → Byte) (dst n : Word32) (byte : Byte) :=
  ∀ x : Addr32, x - dst < n → m x = byte

theorem Filled.store {dst cursor : Word32} {v : Nat}
    (h : Filled m dst (cursor - dst) (BitVec.ofNat 8 v)) :
    Filled (writeLE m cursor v 1) dst (cursor + 1 - dst) (BitVec.ofNat 8 v) := by
  intro x hit
  simp only [writeLE]
  split
  · rfl
  · apply h
    bv_omega

theorem Filled.word_zero {dst n a : Word32} (h : Filled m dst n 0)
    (ok : ∀ j : Fin 4, a + BitVec.ofNat 32 j.val - dst < n) : read32 m a = 0 := by
  have eq : readLE m a 4 = readLE (fun _ => 0) a 4 :=
    readLE_congr fun j hj => h _ (ok ⟨j,hj⟩)
  exact (congrArg (BitVec.ofNat 32) eq).trans (by simp [readLE])

theorem Frame.buffer {dst size : Word32} (fr : Frame (bufferFrame dst size) m m')
    (incl : ∀ x : Addr32, (x - dst).toNat < size.toNat → Q.writable x) : Frame Q m m' := by
  apply fr.weaken
  rintro x ⟨r,hr,hit⟩
  obtain rfl := List.mem_singleton.mp hr
  exact incl x hit

/-- Propagate a postcondition to the exit itself. The step may represent
a whole nested call, provided it establishes the invariant and frame. -/
theorem run_post_frame {move : State → State → Prop} {inside inv : State → Prop}
    (run : Core.Run move inside s t) (start : inv s)
    (advance : ∀ {u v}, inside u → inv u → move u v → inv v ∧ Frame Q u.mem v.mem) :
    inv t ∧ Frame Q s.mem t.mem := by
  induction run with
  | done => exact ⟨start,fun _ _ => rfl⟩
  | step h st _ ih =>
    obtain ⟨next,fr⟩ := advance h start st
    obtain ⟨post,rest⟩ := ih next
    exact ⟨post,fr.trans rest⟩

/-- A successful register call in Thumb state requires an odd target.
The callee starts with the caller's memory and every register except LR. -/
theorem Step.blx {r : Reg4} (st : Step prof c P s t)
    (op : c.instr s.pc = some (.blx r)) (clear : s.itState = 0) :
    (s.reg r).getLsbD 0 = true ∧ t.pc = returnPc (s.reg r) ∧
    t.regs 14 = ((s.pc + 2) ||| 1) ∧ t.itState = 0 ∧ t.mem = s.mem ∧
    ∀ k, k ≠ 14 → t.regs k = s.regs k := by
  have he := st.exec_of_instr op
  simp [Armv7EM.exec,Profile.allowsFeature,Instr.feature,itIllegal,State.inITBlock,clear,spWriteGuard] at he
  obtain ⟨odd,rfl⟩ := he
  simp [State.advanceIT,State.setPc,State.setReg,State.inITBlock,clear,returnPc,Reg4.lr,Reg4.pc,odd]
  intro k hk
  simp [hk]

theorem Step.bx_lr (st : Step prof c P s t) (op : c.instr s.pc = some (.bx 14))
    (clear : s.itState = 0) :
    t.pc = returnPc (s.reg 14) ∧ t.itState = 0 ∧ t.halted = false ∧
    t.regs = s.regs ∧ t.mem = s.mem := by
  have he := st.exec_of_instr op
  have live : s.halted = false := by cases st; assumption
  simp [Armv7EM.exec,Profile.allowsFeature,Instr.feature,itIllegal,State.inITBlock,clear,
    spWriteGuard,bxWritePC] at he
  obtain ⟨_,⟨_,_,rfl⟩,rfl⟩ := he
  simp [State.advanceIT,State.setPc,State.inITBlock,clear,returnPc,live]

end NoCompiler.ISA.Armv7EM
