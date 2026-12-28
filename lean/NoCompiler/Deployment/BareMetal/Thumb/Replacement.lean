import NoCompiler.Deployment.BareMetal.Thumb.TypedStartup
import NoCompiler.Deployment.BareMetal.Thumb.HardwareRefine
import NoCompiler.Deployment.BareMetal.Thumb.InPlace
open NoCompiler.ISA.Thumb NoCompiler.ISA.Thumb.Typed

namespace NoCompiler.Deployment.BareMetal.Thumb.Flash
open NoCompiler.Deployment.BareMetal.Thumb.Flash

open NoCompiler.ISA.Thumb NoCompiler.ISA.Thumb.Typed

/-- ELF and closed-program evidence reusable across different legal power-on states. -/
structure LaunchCertificate (prof : Profile) (bytes : ByteArray) where
  board : Board
  image : NoCompiler.Deployment.ELF.Image.Image
  code : NoCompiler.ISA.Thumb.Code
  base : Nat
  bootDom : Dom32
  bootPerm : Perm32
  fuel : Nat
  program : List Fn
  callee : Addr32
  sig : Typed.Sig
  body : Dom32
  parsed : NoCompiler.Deployment.ELF.Image.parse bytes = some image
  boardOk : check board image = true
  bound : NoCompiler.Deployment.Binding.thumbBind image base code = true
  address : code.base = BitVec.ofNat 32 base
  bootProtected : NoCompiler.ISA.Thumb.Protected code bootPerm
  typed : NoCompiler.ISA.Thumb.Typed.Prog.check prof code [] program = true
  registered : (NoCompiler.ISA.Thumb.Typed.Prog.lib [] program).lookup callee = some (sig, body)
  /-- The launched function is total (not `partial`). -/
  total : sig.isPartial = false := by rfl

def LaunchCertificate.powerOn {prof : Profile} {bytes : ByteArray}
    (side : LaunchCertificate prof bytes) (seed : NoCompiler.ISA.Thumb.State) : NoCompiler.ISA.Thumb.State :=
  initial side.board side.image seed

/-- Startup conditions for a specific handoff. Replay, ABI entry and the typed
contract all refer to the same state reached from the cold-reset memory. -/
structure LaunchCertificate.Ready {prof : Profile} {bytes : ByteArray}
    (side : LaunchCertificate prof bytes) (T : TokEnv32) (args : Logic.Val × TokFp32)
    (seed out : NoCompiler.ISA.Thumb.State) : Prop where
  replay : NoCompiler.Deployment.BareMetal.Thumb.BootPrefix.run prof side.code side.bootPerm side.bootDom side.fuel
    (side.powerOn seed) = some out
  entry : NoCompiler.ISA.Thumb.Entry side.body side.callee out
  pre : NoCompiler.ISA.Thumb.Typed.Sig32.Pre side.sig T args.1 args.2 out
  protectedCode : NoCompiler.ISA.Thumb.Protected side.code ((NoCompiler.ISA.Thumb.Typed.Sig32.spec side.sig T).perm args out)

theorem LaunchCertificate.Ready.start {prof : Profile} {bytes : ByteArray}
    {side : LaunchCertificate prof bytes} {T : TokEnv32} {args : Logic.Val × TokFp32}
    {seed out : NoCompiler.ISA.Thumb.State} (ready : side.Ready T args seed out) :
    NoCompiler.ISA.Thumb.HwRun prof side.bootDom (side.powerOn seed) out ∧ side.code.Loaded out.mem ∧
    NoCompiler.ISA.Thumb.Exec prof side.code ((NoCompiler.ISA.Thumb.Typed.Sig32.spec side.sig T).perm args out) side.body
      ((NoCompiler.ISA.Thumb.Typed.Sig32.spec side.sig T).Done args out) out :=
  check_after_boot ⟨side.parsed, side.boardOk⟩ side.bound side.address ready.replay
    side.bootProtected side.typed side.registered side.total ready.entry ready.pre ready.protectedCode

open NoCompiler.Rel NoCompiler.Rel.Symbolic.MicroOp NoCompiler.Rel.Gen in
/-- Two firmware images and the shared check of their independently loaded bodies. -/
structure ReplacementCertificate (prof : Profile) (left right : ByteArray) where
  original : LaunchCertificate prof left
  candidate : LaunchCertificate prof right
  sameBoard : original.board = candidate.board
  slotLo : Nat
  slotHi : Nat
  sameFlash : sameOutside original.image candidate.image slotLo slotHi = true
  cert : Cert
  shared : List Nat
  checked : checkRelated (NoCompiler.ISA.Thumb.Rel.isa prof) (decArithWith (refutesT cert.table cert.search))
    NoCompiler.ISA.Thumb.Rel.keepRegs original.code original.body (original.callee.zeroExtend 64)
    candidate.code candidate.body (candidate.callee.zeroExtend 64) cert shared = true

/-- The certified slot is the only location where the flashed bytes can differ. -/
theorem ReplacementCertificate.flashUnchanged {prof : Profile} {left right : ByteArray}
    (p : ReplacementCertificate prof left right) (a : Nat)
    (outside : ¬ (p.slotLo ≤ a ∧ a < p.slotHi)) :
    flashByte p.original.image a = flashByte p.candidate.image a :=
  sameOutside_sound p.sameFlash a outside

open NoCompiler.Rel NoCompiler.Rel.Symbolic.MicroOp NoCompiler.Rel.Gen in
/-- From the two cold-reset states, match every finished candidate body run with an
original run. The checked relation measures each body's memory effects relative
to its own loaded entry memory. -/
theorem ReplacementCertificate.sound {prof : Profile} {left right : ByteArray}
    (p : ReplacementCertificate prof left right) {T : TokEnv32} {argsL argsR : Logic.Val × TokFp32}
    {seedL seedR s t : NoCompiler.ISA.Thumb.State}
    (leftReady : p.original.Ready T argsL seedL s)
    (rightReady : p.candidate.Ready T argsR seedR t)
    (entries : RelatedEntry (M := NoCompiler.ISA.Thumb.Rel.mach prof) p.cert p.shared
      (p.candidate.callee.zeroExtend 64) s t)
    (retR : ¬ (NoCompiler.ISA.Thumb.Rel.mach prof).inDom p.candidate.body ((NoCompiler.ISA.Thumb.Rel.mach prof).retPc
      ((NoCompiler.ISA.Thumb.Rel.mach prof).reg s (NoCompiler.ISA.Thumb.Rel.isa prof).ra)))
    (pre : ∀ fact ∈ p.cert.pre, fact.B (relatedEnv (M := NoCompiler.ISA.Thumb.Rel.mach prof) p.cert s t) = true) :
    NoCompiler.ISA.Thumb.HwRun prof p.original.bootDom (p.original.powerOn seedL) s ∧
    NoCompiler.ISA.Thumb.HwRun prof p.candidate.bootDom (p.candidate.powerOn seedR) t ∧
    (∃ r, NoCompiler.ISA.Thumb.HwRun prof p.candidate.body t r ∧ ¬ NoCompiler.ISA.Thumb.InD p.candidate.body r) ∧
    (∀ r, NoCompiler.ISA.Thumb.HwRun prof p.candidate.body t r → ¬ NoCompiler.ISA.Thumb.InD p.candidate.body r →
      ∃ l, NoCompiler.ISA.Thumb.HwRun prof p.original.body s l ∧ ¬ NoCompiler.ISA.Thumb.InD p.original.body l ∧
        NoCompiler.Rel.Gen.FinalFrom (M := NoCompiler.ISA.Thumb.Rel.mach prof) NoCompiler.ISA.Thumb.Rel.keepRegs
          (NoCompiler.ISA.Thumb.Rel.isa prof) p.cert.outs p.cert.zone s l r ((NoCompiler.ISA.Thumb.Rel.mach prof).mem t)) := by
  obtain ⟨bootL, loadL, execL⟩ := leftReady.start
  obtain ⟨bootR, loadR, execR⟩ := rightReady.start
  obtain ⟨r, complete, outside, _⟩ := execR.finishesHardware loadR rightReady.protectedCode
  refine ⟨bootL, bootR, ⟨r, complete, outside⟩, fun _ run exit => ?_⟩
  have pc : (NoCompiler.ISA.Thumb.Rel.mach prof).pc s = p.original.callee.zeroExtend 64 :=
    congrArg (·.zeroExtend 64) leftReady.entry.pc
  have hretL : ¬ (NoCompiler.ISA.Thumb.Rel.mach prof).inDom p.original.body ((NoCompiler.ISA.Thumb.Rel.mach prof).retPc
      ((NoCompiler.ISA.Thumb.Rel.mach prof).reg s (NoCompiler.ISA.Thumb.Rel.isa prof).ra)) := by
    intro ⟨_, h⟩
    dsimp only [NoCompiler.ISA.Thumb.Rel.mach, NoCompiler.ISA.Thumb.Rel.isa] at h
    rw [NoCompiler.ISA.Thumb.Rel.regN_reg4 s NoCompiler.ISA.Thumb.Reg4.lr (by decide), NoCompiler.ISA.Thumb.Rel.returnPc_eq] at h
    exact leftReady.entry.retOutside h
  have link : (NoCompiler.ISA.Thumb.Rel.mach prof).retOk ((NoCompiler.ISA.Thumb.Rel.mach prof).reg s
      (NoCompiler.ISA.Thumb.Rel.isa prof).ra) := by
    dsimp only [NoCompiler.ISA.Thumb.Rel.mach, NoCompiler.ISA.Thumb.Rel.isa, NoCompiler.ISA.Thumb.Rel.retOk32]
    rw [NoCompiler.ISA.Thumb.Rel.regN_reg4 s NoCompiler.ISA.Thumb.Reg4.lr (by decide)]
    refine ⟨?_, ?_⟩
    · have fits : (s.reg NoCompiler.ISA.Thumb.Reg4.lr).toNat < 2 ^ 64 :=
        Nat.lt_trans (s.reg NoCompiler.ISA.Thumb.Reg4.lr).isLt (by decide)
      simpa only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits]
        using leftReady.entry.lrNotExc
    · simpa only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide,
        decide_true, Bool.true_and] using leftReady.entry.lrThumb
  exact NoCompiler.Deployment.BareMetal.Thumb.checked_related_hardware p.checked pc leftReady.entry.live leftReady.entry.itClear
    entries hretL retR link pre
    execL execR loadL loadR leftReady.protectedCode rightReady.protectedCode run exit

end NoCompiler.Deployment.BareMetal.Thumb.Flash
