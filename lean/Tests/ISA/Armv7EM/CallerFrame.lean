import NoCompiler

open NoCompiler.ISA.Armv7EM

-- The public entry point must expose the block decomposition lemmas.
example {step : State → State → Prop} {whole part : State → Prop} {s t : State}
    (run : NoCompiler.Core.Run step whole s t) (inside : whole s)
    (sub : ∀ x, part x → whole x) :
    ∃ u v, step s u ∧ NoCompiler.Core.Run step part u v ∧ NoCompiler.Core.Run step whole v t :=
  run.call inside sub

-- Adjacent stack and output regions, and read-only aliasing.
example : separatesWords ⟨[⟨100,4⟩],[⟨44,56⟩,⟨104,8⟩]⟩ [100] = true := by decide
-- Only the last byte of the second word is writable.
example : separatesWords ⟨[],[⟨44,56⟩,⟨108,1⟩]⟩ [100,105] = false := by decide
-- Both the read and the permitted write may cross address zero.
example : separatesWords ⟨[],[⟨0,1⟩]⟩ [0xfffffffd] = false := by decide
example : separatesWords ⟨[],[⟨0xffffffff,2⟩]⟩ [0] = false := by decide
example : separatesWords ⟨[],[⟨0xffffffff,0⟩]⟩ [0xfffffffd] = true := by decide

-- Adjacent regions may jointly cover a single access, even across zero.
example : coversBytes [⟨0xfffffffe,2⟩,⟨0,2⟩] 0xfffffffe#32 4 = true := by decide
example : coversBytes [⟨0xfffffffe,2⟩,⟨1,2⟩] 0xfffffffe#32 4 = false := by decide
example : coversBytes [] 123#32 0 = true := by decide

-- The shared predicates also handle smaller address spaces and wider accesses.
example : coversBytes [⟨254,2⟩,⟨0,6⟩] 254#8 8 = true := by decide
example : NoCompiler.Machine.separatesBytes [⟨5,1⟩] [254#8] 8 = false := by decide
example : NoCompiler.Machine.separatesBytes [⟨6,1⟩] [254#8] 8 = true := by decide

-- A caller can allow arbitrary writes while a local proof rules them all out.
example {prof : Profile} {c : Code} {P : Perm32} {inside : State → Prop} {s t : State}
    (run : NoCompiler.Core.Run (Step prof c P) inside s t)
    (pure : ∀ u, inside u → ∃ i, c.instr u.pc = some i ∧ ∀ a k, access prof i u ≠ .wr a k) :
    t.mem = s.mem := by
  have fr := run_frame_of_invariant (Q := ⟨[],[]⟩) run (inv := fun _ => True) trivial (by
    intro u v h _ st
    obtain ⟨i,hi,no⟩ := pure u h
    exact ⟨st.frame_of_writes hi fun {a k} hw => False.elim (no a k hw),fun _ => trivial⟩)
  funext x
  exact fr x (fun ⟨_,h,_⟩ => List.not_mem_nil h)

-- Two calls writing the same wrapping buffer preserve the next word.
example : separatesWords (bufferFrame 0xfffffffe 4) [1] = false := by decide
example : separatesWords (bufferFrame 0 0) [0] = true := by decide
example {m m' m'' : Addr32 → Byte} (first : Frame (bufferFrame 0xfffffffe 4) m m')
    (second : Frame (bufferFrame 0xfffffffe 4) m' m'') :
    read32 m'' 2 = read32 m 2 :=
  (first.trans second).word (words := [2]) (by decide) (by simp)

-- Saving two registers wraps the second word to zero. An adjacent scratch
-- region cannot change it, even if the first saved word is overwritten.
example {s : State} {m : Addr32 → Byte}
    (h : Frame (bufferFrame 0xfffffffc 4) (storeRegs s.mem 0xfffffffc s [4,14]) m) :
    read32 m 0 = s.reg 14 := h.savedReg 1 (by decide) (by decide) (by decide)

example {prof : Profile} {c : Code} {s t : State} {P : Perm32}
    (step : Step prof c P s t) (ins : c.instr s.pc = some (.blx 3))
    (clear : s.itState = 0) (nullTarget : s.reg 3 = 0) : False := by
  have odd := (step.blx ins clear).1
  simp [nullTarget] at odd

example {m : Addr32 → Byte} (h : Filled m 0xfffffffe 4 0) :
    read32 m 0xfffffffe = 0 := h.word_zero (by decide)

example {prof : Profile} {c : Code} {s t : State} {P : Perm32}
    (step : Step prof c P s t) (ins : c.instr s.pc = some (.bx 14))
    (clear : s.itState = 0) : t.pc = returnPc (s.reg 14) :=
  (step.bx_lr ins clear).1
