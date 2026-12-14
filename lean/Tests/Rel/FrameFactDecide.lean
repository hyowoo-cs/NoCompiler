import NoCompiler.Rel.Symbolic.Arithmetic.Decide

/-! The frame's disjointness fact (`Gen.disjT`, put on the path by `Gen.addFact` as the
assumption `ite c true false`) as the decider reads it, on the goal `arm_nn_mat_mult_nt_t_s8`'s
check leaves open at cut 0x26a4c: a store through `x3` (`v236`) and the reload of `d8` from
the frame (`sp - 96`, `sp` the entry's). With the fact the two addresses differ. -/
namespace Tests.Rel.FrameFactDecide
open NoCompiler NoCompiler.Rel

/-- `v236 == sp - 96` -/
def q : Tm := (.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.add (.var 31) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.var 236))) (.lit 0xffffffffffffffa0#64)) (.lit 0x0#64))

/-- The path: the cut's fact on two counters, the frame fact, `sp ≥ 2^16`. -/
def P : List (Tm × Bool) := [((.br NoCompiler.BrOp.beq (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.and (.var 237) (.lit 0xffffffff#64)) (.rop NoCompiler.ROp.mul (.lit 0xffffffffffffffff#64) (.rop NoCompiler.ROp.and (.lit 0xffffffff#64) (.rop NoCompiler.ROp.add (.var 243) (.lit 0x1#64))))) (.lit 0x0#64)), true), ((.ite (.ite (.bnot (.br NoCompiler.BrOp.bltu (.rop NoCompiler.ROp.add (.var 236) (.lit 0x1#64)) (.var 236))) (.ite (.bnot (.br NoCompiler.BrOp.bltu (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sub (.var 31) (.lit 0x150#64)) (.lit 0x150#64)) (.rop NoCompiler.ROp.sub (.var 31) (.lit 0x150#64)))) (.ite (.bnot (.br NoCompiler.BrOp.bltu (.rop NoCompiler.ROp.sub (.var 31) (.lit 0x150#64)) (.rop NoCompiler.ROp.add (.var 236) (.lit 0x1#64)))) (.blit true) (.bnot (.br NoCompiler.BrOp.bltu (.var 236) (.rop NoCompiler.ROp.add (.rop NoCompiler.ROp.sub (.var 31) (.lit 0x150#64)) (.lit 0x150#64))))) (.blit false)) (.blit false)) (.blit true) (.blit false)), true), ((.br NoCompiler.BrOp.bltu (.var 31) (.lit 0x10000#64)), false)]

def sp : Tm := .var 31
def v : Tm := .var 236
def lo : Tm := .rop .sub sp (.lit 0x150#64)
def hiT : Tm := .rop .add lo (.lit 0x150#64)
def v1 : Tm := .rop .add v (.lit 1#64)
def ule (a b : Tm) : Tm := .bnot (.br .bltu b a)
def big : Tm × Bool := (.br .bltu sp (.lit 0x10000#64), false)
/-- `v + 1 ≤ lo`, `hi ≤ v`, their disjunction, the whole fact (`disjT v 1 lo 336`) -/
def c1 : Tm := ule v1 lo
def c2 : Tm := ule hiT v
def orT : Tm := .ite c1 (.blit true) c2
def andT : Tm := .ite (ule v v1) (.ite (ule lo hiT) orT (.blit false)) (.blit false)

#guard refutes [(q, true), big, (c1, true)]
#guard refutes [(q, true), big, (c2, true)]
#guard refutes [(q, true), big, (orT, true)]
#guard refutes [(q, true), big, (andT, true)]
#guard refutes [(q, true), big, (.ite andT (.blit true) (.blit false), true)]

-- the store's address is not the frame slot
#guard refutes ((q, true) :: P)
#guard decArith P q == some false

/-! dw3x3's open goal at the reload of the shift table `v6` (`.rodata` 0x3180) past the frame's
stores: the store's address is sp's, the table's slot one of 0x3180, 0x3188. With
`pre sp >=u 0x10000` the aliasing case is impossible. -/
def eqK (k : Word) : Tm := .br .beq (.rop .add sp (.lit (0 - k))) (.lit 0)
def alias : Tm := .ite (eqK 0x3180) (.blit false) (.ite (eqK 0x3188) (.blit false) (.blit true))

#guard decArith [big] alias == some true

end Tests.Rel.FrameFactDecide
