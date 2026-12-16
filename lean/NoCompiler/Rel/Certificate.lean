import NoCompiler.Rel.Symbolic.Exec
import NoCompiler.Rel.Symbolic.Jump
import NoCompiler.Rel.Symbolic.Lemma
import NoCompiler.Logic.Certificate

/-
The relational checker.

A certificate gives the observation (result registers, the stack zone), facts assumed at the
entry, and cut points: pairs of program points (one per side) with a relational invariant, the
loops' synchronisation. Between cut points the two sides run one after the other (a product
program in sequence form): the left side's paths first, then the right side's from each of
them, under the conditions the left side took. A pair of path ends must both return (then the
results and the memory outside the zone must agree), or both reach the two points of one cut
(then its invariant must hold). Loops are cut, so every segment is finite.

The invariant of a cut: register `r` of the left side holds `e` (a term over the entry
variables `var 0..31` and the cut's variables), likewise on the right, both memories are one
memory `mvar mv`, and facts hold. Each cut variable is pinned by a register written as exactly
`var v`; at the end of a segment the variable is that register's symbolic value.
-/
namespace NoCompiler.Rel

structure Cut where
  pcL : Word
  pcR : Word
  /-- The visit of each point that ends a segment (2 for a loop unrolled twice on one side). -/
  kL : Nat := 1
  kR : Nat := 1
  /-- The visit that ends a segment from the entry (`0`: `kL` / `kR`): a loop run twice per
      segment on one side, whose cut is reached after its first iteration from the entry. -/
  k0L : Nat := 0
  k0R : Nat := 0
  /-- The visit of every cut point that ends a segment from this cut (`0`: each cut's `kL` /
      `kR`): a loop whose iterations per segment differ by where the segment starts (a vector
      loop's cut and a scalar remainder's at the same left loop head). -/
  kSL : Nat := 0
  kSR : Nat := 0
  /-- Word variables bound at the cut (≥ 32). -/
  vars : List Nat := []
  /-- The memory both sides have at the cut. -/
  mem : Nat := 1
  /-- Optional separate memory name for the right side at this cut. -/
  memRight : Option Nat := none
  /-- Check an existing memory binding without replacing it at the cut. -/
  keepMemL : Bool := false
  keepMemR : Bool := false
  regsL : List (Reg × Tm) := []
  regsR : List (Reg × Tm) := []
  /-- Slots from 64 on (AArch64's vector lanes) bound at the cut, each side's (`Isa.xget`). -/
  xregsL : List (Nat × Tm) := []
  xregsR : List (Nat × Tm) := []
  facts : List Tm := []
  /-- Stack slots of each side at the cut (address, width, value): the side's memory is the
      common memory `mvar mem` with these stored. Each side's other bytes are the common ones. -/
  slotsL : List (Tm × Nat × Tm) := []
  slotsR : List (Tm × Nat × Tm) := []
  /-- The common memory is the right side's at the end of a segment (else the left's). -/
  baseR : Bool := false
  /-- The common memory is what lies below the left side's stores (both sides keep their own
      stores as slots); overrides `baseR`. -/
  baseC : Bool := false
  /-- The left side has returned (its pc is the entry `ra`; `pcL` is not used): the right side
      finishes alone. -/
  retL : Bool := false
  /-- Facts the unary type checker guarantees whenever the left (right) side is at this cut,
      over the entry registers (`var r`, `r < 32`) and the side's registers at the cut
      (`hv false r`, `hv true r`). Assumed here, not checked (`Cert.Uni`). -/
  uniL : List Tm := []
  uniR : List Tm := []
  /-- Which sides run in the segments that start here (at least one): a product program may
      move one side while the other waits. -/
  stepL : Bool := true
  stepR : Bool := true
  /-- Values handed to the next point's variables, as terms of this point's segment (its
      variables, its start registers `hv`): a variable the next point cannot pin from a
      register or slot (the value of an earlier point, kept). -/
  carry : List (Nat × Tm) := []
  deriving Repr

structure Cert where
  /-- Result registers. -/
  outs : List Reg
  /-- Stack bytes below the entry `sp` not compared. -/
  zone : Nat
  /-- Conditions on the entry registers (`var r`) and memory (`mvar 0`). -/
  pre : List Tm := []
  /-- Right entry memory name. Zero uses the shared entry memory name. -/
  entryMemR : Nat := 0
  /-- Bytes below the entry `sp` where the right entry memory may differ from the left one
      (`rightEntryZ`: there the right side reads its own unknown words). Zero: the same memory. -/
  entryZone : Nat := 0
  cuts : List Cut := []
  fuel : Nat := 4096
  /-- Refutation certificates found beforehand (Rel/Arith.lean `RefTable`): the kernel checks
      them instead of searching. -/
  table : List (List (Tm × Bool) × List Logic.Cert) := []
  /-- Search for refutations the table does not have (off: they fail, the kernel searches
      nothing). -/
  search : Bool := true
  /-- Nonlinear lemmas to use (Rel/Symbolic/Lemma.lean): when a condition is undecided, each
      hint whose premises the path proves adds its conclusions. -/
  lemmas : List Hint := []
  /-- Callee entries whose calls are one step each (Gen `summ`, on instruction sets that allow it). -/
  calls : List Word := []
  /-- Exit addresses outside both code regions (a tail call to a fixed function, a hot patch's
      fallback). A path that jumps to one ends there; two path ends at the same exit are
      compared like two returns (results, kept registers, memory outside the zone). The checker
      rejects an exit inside either region. -/
  exits : List Word := []
  /-- Callee entries called on both sides, unchanged (Gen/SameCall.lean): a path ends at one, two
      ends at the same one with equal registers (but the return address) and memory continue
      after the two calls. Only the same-callee checker (`checkWithC`) reads it. -/
  same : List Word := []
  /-- Named call sites `(return address, K)`: a call of a `same` callee returning there keeps the
      callee-saved registers and the caller's frame `[sp, sp + K)` (a hypothesis of the theorem,
      `SameCalls.frame`). -/
  frames : List (Word × Nat) := []
  /-- Entries of the function itself (its own PLT stub, Gen/SameCall.lean): a call there is one
      step whose results the theorem relates by induction on the nesting depth (`zone` 0, no
      `pre`; ISA/AArch64/Rel/SelfCall.lean). -/
  self : List Word := []
  /-- Callee ABI facts `(entry, reads, results)` for `same` entries: a call of the entry reads
      only the registers `reads` (with sp and the memory) and leaves the registers `results` (and
      the memory) a function of those; a hypothesis of the theorem (`CallT.det`). An entry not
      listed reads and determines every register (but the return address). -/
  abi : List (Word × List Reg × List Reg) := []
  /-- The registers the function itself reads at its entry, besides sp and the callee-saved
      ones (`Gen.selfIn`; empty: all): the theorem relates two runs from entries that agree on
      those, and a self call needs only those equal. -/
  selfReads : List Reg := []
  deriving Repr

def entrySide (e : Word) : Side := ⟨some e, fun r => .var r, .mvar 0⟩

/-- The right entry uses its declared memory slot throughout exploration. -/
def Cert.rightEntry (X : Cert) (e : Word) : Side :=
  { entrySide e with mem := .mvar X.entryMemR }

/-! ## A right entry memory that differs in a zone

`Cert.entryZone = z`: the right function starts with the left one's memory except in the `z`
bytes below the entry `sp` (dead stack of an earlier call, `Walk`'s `AgreeZ`). The right entry
memory is the shared one with each 8-byte word of the zone overwritten by its own variable
`var (zoneVar + i)`; the soundness theorem (`checkWith_soundZ`) binds these to the right
state's words. -/

/-- The first index of the zone's word variables (far above the registers and cut variables). -/
def zoneVar : Nat := 1048576

/-- The address of the `i`-th word of the `z`-byte zone below the entry `sp` (`var 2`). -/
def zoneAddr (z i : Nat) : Tm :=
  nf (.rop .add (.var 2) (.lit (BitVec.ofNat 64 (8 * i) - BitVec.ofNat 64 z)))

/-- `base` with the first `n` words of the `z`-byte zone stored from their variables. -/
def zoneMemN (z : Nat) (base : Tm) : Nat → Tm
  | 0 => base
  | n + 1 => .st 8 (zoneMemN z base n) (zoneAddr z n) (.var (zoneVar + n))

/-- The memory `base` with the whole zone unknown. -/
def zoneMem (z : Nat) (base : Tm) : Tm := zoneMemN z base (z / 8)

/-- Word variables only below `k`. -/
def Tm.varsBelow (k : Nat) : Tm → Bool
  | .var i => decide (i < k)
  | .rop _ a b => a.varsBelow k && b.varsBelow k
  | .rwop _ a b => a.varsBelow k && b.varsBelow k
  | .br _ a b => a.varsBelow k && b.varsBelow k
  | .uop _ a => a.varsBelow k
  | .sh _ a _ => a.varsBelow k
  | .shw _ a _ => a.varsBelow k
  | .b2w a => a.varsBelow k
  | .bnot a => a.varsBelow k
  | .ld _ m a => m.varsBelow k && a.varsBelow k
  | .uf _ a b c => a.varsBelow k && b.varsBelow k && c.varsBelow k
  | .ite c a b => c.varsBelow k && a.varsBelow k && b.varsBelow k
  | .st _ m a v => m.varsBelow k && a.varsBelow k && v.varsBelow k
  | _ => true

/-- The right entry of a check: `rightEntry` with the zone's words unknown. -/
def Cert.rightEntryZ (X : Cert) (e : Word) : Side :=
  { X.rightEntry e with mem := zoneMem X.entryZone (.mvar X.entryMemR) }

/-- A zone is whole words, below an unsplit entry memory, and the entry facts do not mention its
    variables. -/
def Cert.zoneOk (X : Cert) : Bool :=
  X.entryZone == 0 ||
    (X.entryMemR == 0 && X.entryZone % 8 == 0 && decide (X.entryZone < 2 ^ 64) &&
      X.pre.all (Tm.varsBelow zoneVar))

/-- A side's memory at a cut: the common memory with its slots stored. -/
def cutMem (slots : List (Tm × Nat × Tm)) (mv : Nat) : Tm :=
  slots.foldr (fun s m => .st s.2.1 m s.1 s.2.2) (.mvar mv)

def cutSide (side : Bool) (p : Option Word) (regs : List (Reg × Tm)) (slots : List (Tm × Nat × Tm))
    (mv : Nat) (xregs : List (Nat × Tm) := []) : Side :=
  ⟨p, fun r => match regs.find? (fun q => q.1.val == r) with
    | some q => q.2
    | none =>
      match xregs.find? (fun q => q.1 == r) with
      | some q => q.2
      | none => .hv side r, cutMem slots mv⟩

/-- The load that reads back a slot of `w` bytes. -/
def ldOfWidth : Nat → LdOp
  | 1 => .lbu | 2 => .lhu | 4 => .lwu | _ => .ld

def factsPath (fs : List Tm) : Path := fs.map fun f => litOf (norm f)

/-- A unary fact of side `side`: entry registers, that side's registers, no memory. -/
def uniOk (side : Bool) : Tm → Bool
  | .var i => decide (i < 32)
  | .hv s _ => s == side
  | .mvar _ => false
  | .lit _ | .blit _ => true
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => uniOk side a && uniOk side b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => uniOk side a
  | .st _ m a v | .ite m a v => uniOk side m && uniOk side a && uniOk side v
  | .uf .. => false

/-- Write a side's registers at the cut (`hv`) as the cut state's terms for them. -/
def substHv (σL σR : Side) : Tm → Tm
  | .hv s r =>
    if h : r < 32 then
      let t := (if s then σR else σL).get ⟨r, h⟩
      if t.isW then t else .hv s r
    else .hv s r
  | .rop op a b => .rop op (substHv σL σR a) (substHv σL σR b)
  | .rwop op a b => .rwop op (substHv σL σR a) (substHv σL σR b)
  | .uop op a => .uop op (substHv σL σR a)
  | .sh op a n => .sh op (substHv σL σR a) n
  | .shw op a n => .shw op (substHv σL σR a) n
  | .ld op m a => .ld op (substHv σL σR m) (substHv σL σR a)
  | .b2w c => .b2w (substHv σL σR c)
  | .br op a b => .br op (substHv σL σR a) (substHv σL σR b)
  | .bnot c => .bnot (substHv σL σR c)
  | .ite c a b => .ite (substHv σL σR c) (substHv σL σR a) (substHv σL σR b)
  | .st w m a v => .st w (substHv σL σR m) (substHv σL σR a) (substHv σL σR v)
  | .uf k a b c => .uf k (substHv σL σR a) (substHv σL σR b) (substHv σL σR c)
  | t => t

/-- Replace the cut's variables and the selected memory variables. -/
def substUsing (θ μ : Nat → Option Tm) : Tm → Tm
  | .var i => (θ i).getD (.var i)
  | .mvar j => (μ j).getD (.mvar j)
  | .hv s r => .hv s r
  | .lit x => .lit x
  | .blit b => .blit b
  | .rop op a b => .rop op (substUsing θ μ a) (substUsing θ μ b)
  | .rwop op a b => .rwop op (substUsing θ μ a) (substUsing θ μ b)
  | .uop op a => .uop op (substUsing θ μ a)
  | .sh op a n => .sh op (substUsing θ μ a) n
  | .shw op a n => .shw op (substUsing θ μ a) n
  | .ld op m a => .ld op (substUsing θ μ m) (substUsing θ μ a)
  | .b2w c => .b2w (substUsing θ μ c)
  | .br op a b => .br op (substUsing θ μ a) (substUsing θ μ b)
  | .bnot c => .bnot (substUsing θ μ c)
  | .ite c a b => .ite (substUsing θ μ c) (substUsing θ μ a) (substUsing θ μ b)
  | .st w m a v => .st w (substUsing θ μ m) (substUsing θ μ a) (substUsing θ μ v)
  | .uf k a b c => .uf k (substUsing θ μ a) (substUsing θ μ b) (substUsing θ μ c)

def subst (θ : Nat → Option Tm) (mv : Nat) (Mt : Tm) : Tm → Tm :=
  substUsing θ (fun j => if j = mv then some Mt else none)

/-- No segment-start register in the term. -/
def noHv : Tm → Bool
  | .hv .. => false
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => noHv a && noHv b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => noHv a
  | .st _ m a v | .ite m a v | .uf _ m a v => noHv m && noHv a && noHv v
  | _ => true

/-- Conditions under which the `ow` bytes at `a` and the `w` bytes at `b` are disjoint: one range
    ends (without wrapping) before the other starts, and the other's last byte does not wrap. -/
def disjLits (a b : Tm) (ow w : Nat) : List (List Tm) :=
  let aw := Tm.rop .add a (.lit (BitVec.ofNat 64 ow))
  let bw := Tm.rop .add b (.lit (BitVec.ofNat 64 w))
  let al := Tm.rop .add a (.lit (BitVec.ofNat 64 (ow - 1)))
  let bl := Tm.rop .add b (.lit (BitVec.ofNat 64 (w - 1)))
  [[.bnot (.br .bltu bw b), .bnot (.br .bltu a bw), .bnot (.br .bltu al a)],
   [.bnot (.br .bltu aw a), .bnot (.br .bltu b aw), .bnot (.br .bltu bl b)]]

/-- `x ∨ y` and `x₁ ∧ … ∧ xₙ` as conditions. -/
def orT (x y : Tm) : Tm := .ite x (.blit true) y
def andT : List Tm → Tm
  | [] => .blit true
  | [x] => x
  | x :: xs => .bnot (orT (.bnot x) (.bnot (andT xs)))

/-- The disjointness condition: one of the cases of `disjLits` (decided as one disjunction, so the
    path's own disjunctions can be split by the decision procedure). -/
def disjT (a b : Tm) (ow w : Nat) : Tm :=
  (disjLits a b ow w).foldr (fun c acc => orT (andT c) acc) (.blit false)

/-- The literal `t = b`, normalised, added to the path. -/
def pushLit (t : Tm) (b : Bool) (P : Path) : Path :=
  let l := litOf (norm t)
  (l.1, if b then l.2 else !l.2) :: P

/-- The variables a term mentions (entry registers, cut variables, registers at a cut). -/
def leaves : Tm → List Tm
  | .var i => [.var i]
  | .hv s r => [.hv s r]
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => leaves a ++ leaves b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => leaves a
  | .ite c a b | .st _ c a b => leaves c ++ leaves a ++ leaves b
  | _ => []

/-- A conditional literal (a disjunction, once encoded). -/
def isIteLit (q : Tm × Bool) : Bool :=
  match q.1 with
  | .ite .. => true
  | _ => false

/-- Some conjunction holds literal by literal: first under the plain literals of the path (the
    disjunctive ones only slow the arithmetic down, and the cases that matter have been split),
    then under all of them. -/
def provesConj (dec : Path → Tm → Option Bool) (P : Path) (cs : List (List Tm)) : Bool :=
  let plain := P.filter (!isIteLit ·)
  (cs.any fun conj => conj.all fun l => dec plain (norm l) == some true) ||
    (plain != P && cs.any fun conj => conj.all fun l => dec P (norm l) == some true)

/-- One of the conjunctions `cs` holds under `P`: literal by literal, or by cases on a conditional
    literal of the path (`ite c x y = b`: `c` and `x = b`, or `¬c` and `y = b`). Each query is
    then small: the cases are split here, not by the arithmetic's branches. -/
def provesCases (dec : Path → Tm → Option Bool) : Nat → Path → List (List Tm) → Bool
  | 0, P, cs => provesConj dec P cs
  | n + 1, P, cs =>
    provesConj dec P cs ||
    -- split on a conditional literal that shares atoms with the goal (the others are irrelevant)
    let goal := cs.flatten.flatMap leaves
    match P.find? (fun q => (match q.1 with | .ite .. => true | _ => false) &&
        (leaves q.1).any (goal.contains ·)) with
    | some (.ite c x y, b) =>
      let P' := P.erase (.ite c x y, b)
      provesCases dec n (pushLit c true (pushLit x b P')) cs &&
        provesCases dec n (pushLit c false (pushLit y b P')) cs
    | _ => false

def disjP (dec : Path → Tm → Option Bool) (P : Path) (a : Tm) (ow : Nat) (b : Tm) (w : Nat) : Bool :=
  decide (w < 2 ^ 64) && decide (ow < 2 ^ 64) &&
    -- literal by literal first: small queries (the one query for the whole condition has a
    -- branch per combination of the cases, and its refutation is what the kernel checks)
    (provesCases dec 3 P (disjLits a b ow w) || dec P (norm (disjT a b ow w)) == some true)

/-- `[a, a + w)` and `[b, b + l)` do not wrap and are disjoint, as a condition (the shape of a
    private frame's fact, `Gen.disjT`). -/
def sepT (a : Tm) (w : Nat) (b : Tm) (l : Nat) : Tm :=
  let aw := Tm.rop .add a (.lit (BitVec.ofNat 64 w))
  let bl := Tm.rop .add b (.lit (BitVec.ofNat 64 l))
  .ite (.bnot (.br .bltu aw a))
    (.ite (.bnot (.br .bltu bl b)) (.ite (.bnot (.br .bltu b aw)) (.blit true) (.bnot (.br .bltu a bl)))
      (.blit false)) (.blit false)

/-- The parts of a `sepT` condition. -/
def sepOf : Tm → Option (Tm × Nat × Tm × Nat)
  | .ite (.bnot (.br .bltu (.rop .add a (.lit w)) _)) (.ite (.bnot (.br .bltu (.rop .add b (.lit l)) _)) _ _) _ =>
    some (a, w.toNat, b, l.toNat)
  | _ => none

/-- `[x, x + n)` lies in `[a, a + W)`, at a constant distance from `a`. -/
def sepRegion (x : Tm) (n : Nat) (a : Tm) (W : Nat) : Bool :=
  match ((lin x).sub (lin a)).const? with
  | some j => decide (j.toNat + n ≤ W)
  | none => false

/-- A path fact `sepT a W s F` puts the load `[x, x + n)` in one of its two regions and the store
    `[b, b + w)` in the other (a private frame's slot and a store through a pointer). -/
def sepCovers (P : Path) (x : Tm) (n : Nat) (b : Tm) (w : Nat) : Bool :=
  P.any fun q => q.2 &&
    match sepOf q.1 with
    | some (a, W, s, F) =>
      q.1 == sepT a W s F && decide (W < 2 ^ 64) && decide (F < 2 ^ 64) &&
        (sepRegion x n a W && sepRegion b w s F || sepRegion x n s F && sepRegion b w a W)
    | none => false

/-- Resolve loads through stores using a constant distance or checked address facts. -/
def resolveP (dec : Path → Tm → Option Bool) (P : Path) (op : LdOp) : Tm → Tm → Tm
  | .st w m b v, a =>
    match ((lin a).sub (lin b)).const? with
    | some k =>
      -- a store at a constant distance the load misses: on to the stores below it (an `-O0`
      -- stack slot read past the buffer stores that follow the slot's own)
      if w ≤ k.toNat ∧ k.toNat + op.width ≤ 2 ^ 64 then resolveP dec P op m a
      else nf (.ld op (.st w m b v) a)
    | none =>
      if sepCovers P a op.width b w || disjP dec P a op.width b w then resolveP dec P op m a
      else if dec P (norm (.br .beq a b)) == some true then nf (.ld op (.st w m b v) b)
      else nf (.ld op (.st w m b v) a)
  -- a table the path gives (`tableLd`: a jump table's entries, from the precondition)
  | m, a => (tableLd dec P op m a).getD (nf (.ld op m a))

/-- An upper bound on a word term's bits, from its form: `t.W ρ < 2 ^ hiB t` (`hiB_lt`). -/
def hiB : Tm → Nat
  | .lit c => c.toNat.log2 + 1
  | .rop .and a b => min (hiB a) (hiB b)
  | .rop .or a b => max (hiB a) (hiB b)
  | .rop .add a b => max (hiB a) (hiB b) + 1
  | .rop .mul (.lit c) a =>
    (if c.toNat = 2 ^ c.toNat.log2 then c.toNat.log2 else c.toNat.log2 + 1) + hiB a
  | .rop .mul a b => hiB a + hiB b
  | .sh .srli a k => hiB a - k
  | .sh .slli a k => hiB a + k
  | .ld .lbu _ _ => 8
  | .ld .lhu _ _ => 16
  | .ld .lwu _ _ => 32
  | _ => 64

/-- `a`'s bits all lie in the constant `c` (a mask that keeps a byte assembled from bytes). -/
def keepsB (a : Tm) (c : Word) : Bool :=
  decide (hiB a < 64) && (BitVec.ofNat 64 (2 ^ hiB a - 1) &&& ~~~c) == 0

/-- Guaranteed zero low bits of a word term (`loB_bit`). -/
def loB : Tm → Nat
  | .rop .mul (.lit c) _ => if c.toNat = 2 ^ c.toNat.log2 then c.toNat.log2 else 0
  | .sh .slli _ k => k
  | .rop .and a b => max (loB a) (loB b)
  | .rop .or a b => min (loB a) (loB b)
  | _ => 0

/-- `t &&& c` with the `or` operands that lie above the constant `c` dropped. -/
def dropHigh (c : Word) : Tm → Tm
  | .rop .or x y =>
    if c.toNat < 2 ^ loB y then dropHigh c x
    else if c.toNat < 2 ^ loB x then dropHigh c y
    else .rop .or x y
  | t => t

/-- `a & c` for a constant `c`: `or` operands above `c` dropped (`dropHigh`), then the mask
    dropped when `a` has no bit outside `c` (`keepsB`, or the path shows it). -/
def andLit (dec : Path → Tm → Option Bool) (P : Path) (a : Tm) (c : Word) (swap : Bool) : Tm :=
  let a := dropHigh c a
  if a.isW && (keepsB a c || dec P (norm (.br .beq (.rop .and a (.lit (~~~c))) (.lit 0))) == some true)
  then a
  else if swap then .rop .and (.lit c) a else .rop .and a (.lit c)

/-- `a & b`, dropped to `a` when the path shows `a` has no bit outside the constant `b` (a mask
    that keeps what is there, e.g. rounding an aligned pointer down). -/
def andP (dec : Path → Tm → Option Bool) (P : Path) (a b : Tm) : Tm :=
  match b with
  | .lit c => andLit dec P a c false
  | _ =>
    match a with
    | .lit c => andLit dec P b c true
    | _ => .rop .and a b

/-- Resolve the conditionals whose condition the path decides, and loads through stores the path
    shows they miss. -/
def simpP (dec : Path → Tm → Option Bool) (P : Path) : Tm → Tm
  | .ite c a b =>
    let c' := simpP dec P c
    match dec P (norm c') with
    | some true => simpP dec P a
    | some false => simpP dec P b
    | none => .ite c' (simpP dec P a) (simpP dec P b)
  | .rop op a b =>
    match op with
    | .and => andP dec P (simpP dec P a) (simpP dec P b)
    | op => .rop op (simpP dec P a) (simpP dec P b)
  | .rwop op a b => .rwop op (simpP dec P a) (simpP dec P b)
  | .uop op a => .uop op (simpP dec P a)
  | .sh op a n => .sh op (simpP dec P a) n
  | .shw op a n => .shw op (simpP dec P a) n
  | .ld op m a => resolveP dec P op (simpP dec P m) (simpP dec P a)
  | .b2w c =>
    let c' := simpP dec P c
    match dec P (norm c') with
    | some b => .lit (bool64 b)
    | none => .b2w c'
  | .br op a b => .br op (simpP dec P a) (simpP dec P b)
  | .bnot c => .bnot (simpP dec P c)
  | .st w m a v => .st w (simpP dec P m) (simpP dec P a) (simpP dec P v)
  | t => t

/-- The condition of some conditional in the term. -/
def iteCond : Tm → Option Tm
  | .ite c _ _ => some c
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => iteCond a <|> iteCond b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => iteCond a
  | .st _ m a v => iteCond m <|> iteCond a <|> iteCond v
  | _ => none

/-- The `ite` occurrences of `t` added to `acc`, stopping once past `k` (so a huge tree costs
    about `k` steps). -/
def iteOccUpTo (k : Nat) : Tm → Nat → Nat
  | t, acc =>
    if acc > k then acc else
    match t with
    | .ite c a b => iteOccUpTo k b (iteOccUpTo k a (iteOccUpTo k c (acc + 1)))
    | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => iteOccUpTo k b (iteOccUpTo k a acc)
    | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => iteOccUpTo k a acc
    | .st _ m a v | .uf _ m a v => iteOccUpTo k v (iteOccUpTo k a (iteOccUpTo k m acc))
    | _ => acc

/-- The condition `eqUnder` splits on: none past 128 `ite` occurrences (a min/max tree, where
    four levels of cases decide nothing and only multiply the decisions). -/
def splitCond (a b : Tm) : Option Tm :=
  if iteOccUpTo 128 b (iteOccUpTo 128 a 0) > 128 then none else iteCond a <|> iteCond b

/-- The constants the path fixes: `(t, c)` for a condition `lin e = 0` on it whose sum is the one
    atom `t` with coefficient 1 (`t = c`, `pathLits_sound`). -/
def pathLits (P : Path) : List (Tm × Word) :=
  P.filterMap fun q =>
    match q with
    | (.br .beq e (.lit z), true) =>
      if z = 0 then
        match lin e with
        | ⟨c, [(k, t)]⟩ => if k = 1 then some (t, -c) else none
        | _ => none
      else none
    | _ => none

/-- `t` with each word subterm the list fixes replaced by its constant. -/
def litSubst (L : List (Tm × Word)) (t : Tm) : Tm :=
  match L.find? (fun q => q.1 == t && t.isW) with
  | some q => .lit q.2
  | none =>
    match t with
    | .rop op a b => .rop op (litSubst L a) (litSubst L b)
    | .rwop op a b => .rwop op (litSubst L a) (litSubst L b)
    | .uop op a => .uop op (litSubst L a)
    | .sh op a n => .sh op (litSubst L a) n
    | .shw op a n => .shw op (litSubst L a) n
    | .ld op m a => .ld op (litSubst L m) (litSubst L a)
    | .ite c a b => .ite (litSubst L c) (litSubst L a) (litSubst L b)
    | .br op a b => .br op (litSubst L a) (litSubst L b)
    | .bnot c => .bnot (litSubst L c)
    | .b2w c => .b2w (litSubst L c)
    | .st w m a v => .st w (litSubst L m) (litSubst L a) (litSubst L v)
    | t => t

/-- `litSubst` with the path's constants (`t` itself when it fixes none). -/
def litsP (P : Path) (t : Tm) : Tm :=
  let L := pathLits P
  if L.isEmpty then t else litSubst L t

/-- The low 32 bits of a word term as those of `lwu(m, p) <<< s`: `(s, m, p)` (`lo32_bit`). Sees
    through a mask `0xffffffff`, a product with a power of two, an `or` with a part of zero low 32
    bits (`loB`), `addw _ 0`, and the high half `srli _ 32` of a join `x ||| 2^32 * y` (`hiB x ≤ 32`). -/
def lo32 : Tm → Option (Nat × Tm × Tm)
  | .ld .lwu m p => some (0, m, p)
  | .rop .mul (.lit c) t =>
    if c.toNat = 2 ^ c.toNat.log2 then (lo32 t).map fun q => (q.1 + c.toNat.log2, q.2) else none
  | .rop .and (.lit c) t => if c = 0xffffffff then lo32 t else none
  | .rop .and t (.lit c) => if c = 0xffffffff then lo32 t else none
  | .rop .or x y => if 32 ≤ loB y then lo32 x else if 32 ≤ loB x then lo32 y else none
  | .rwop .addw t (.lit c) => if c = 0 then lo32 t else none
  | .sh .srli (.rop .or x (.rop .mul (.lit c) y)) k =>
    if k = 32 && c = 0x100000000 && hiB x ≤ 32 then lo32 y else none
  | _ => none

/-- A sign-extended byte of a loaded word as the byte's load: `srai(addw(t, 0), 24)` with the low
    32 bits of `t` those of `lwu(m, p) <<< 8 (3 - k)` is `lb(m, p + k)` (a vector lane's byte,
    widened by shifts, e.g. `ushl` then `sshr #24`) (`sextB_W`). Bottom up over the term. -/
def sextB : Tm → Tm
  | .sh .srai a n =>
    let a := sextB a
    let keep := Tm.sh .srai a n
    if n = 24 then
      match a with
      | .rwop .addw t (.lit c) =>
        if c = 0 then
          match lo32 t with
          | some (s, m, p) =>
            if s = 0 ∨ s = 8 ∨ s = 16 ∨ s = 24 then
              .ld .lb m (.rop .add p (.lit (BitVec.ofNat 64 (3 - s / 8))))
            else keep
          | none => keep
        else keep
      | _ => keep
    else keep
  | .rop op a b => .rop op (sextB a) (sextB b)
  | .rwop op a b => .rwop op (sextB a) (sextB b)
  | .uop op a => .uop op (sextB a)
  | .sh op a n => .sh op (sextB a) n
  | .shw op a n => .shw op (sextB a) n
  | .ite c a b => .ite c (sextB a) (sextB b)
  | t => t

/-- The normal form with `sextB`, normalized again when it changed something. -/
def normB (t : Tm) : Tm := let t' := sextB t; if t' == t then t else norm t'

/-- Reuse the normal form when substituting path constants leaves the term unchanged. -/
def simpWithLits (dec : Path → Tm → Option Bool) (P : Path) (t plain : Tm) : Tm :=
  let t' := litsP P t
  normB (if t' == t then plain else norm (simpP dec P t'))

theorem simpWithLits_eq (dec : Path → Tm → Option Bool) (P : Path) (t : Tm) :
    simpWithLits dec P t (norm (simpP dec P t)) =
      normB (norm (simpP dec P (litsP P t))) := by
  dsimp only [simpWithLits]
  split
  · rename_i h
    rw [beq_iff_eq] at h
    rw [h]
  · rfl

/-- Two words are equal under the path: equal normal forms once the conditionals the path decides
    are resolved, or an equality the decision procedure proves, or both by cases on the condition
    of a remaining conditional (`n` levels). -/
def eqUnder (dec : Path → Tm → Option Bool) : Nat → Path → Tm → Tm → Bool
  | 0, _, _, _ => false
  | n + 1, P, a, b =>
    norm a == norm b ||
    -- first the terms as they are (a path fact such as an input read names the path's variables,
    -- which `litsP` would replace by their constants), then with the path's constants substituted
    -- both forms built before the decider is asked, so its last query is a comparison of the
    -- two words (what a goal log keeps), not a side query of `simpP`
    let a0 := norm (simpP dec P a)
    let b0 := norm (simpP dec P b)
    let a' := simpWithLits dec P a a0
    let b' := simpWithLits dec P b b0
    a0 == b0 || a' == b' || dec P (norm (.br .beq a0 b0)) == some true ||
    ((a' != a0 || b' != b0) && dec P (norm (.br .beq a' b')) == some true) ||
      match splitCond a' b' with
      | some c =>
        let l := litOf (norm c)
        eqUnder dec n ((l.1, l.2) :: P) a b && eqUnder dec n ((l.1, !l.2) :: P) a b
      | none => false

namespace Cut
/-- The memory the common memory variable stands for at the end of a segment. -/
def base (C : Cut) (σL σR : Side) : Tm :=
  if C.baseC then Rel.base σL.mem else if C.baseR then σR.mem else σL.mem

/-- The memory names are bound simultaneously so a replacement term still
refers to the previous segment's valuation. -/
def memories (C : Cut) (σL σR : Side) (j : Nat) : Option Tm :=
  if C.memRight == some j then
    if C.keepMemR then none else some σR.mem
  else if j == C.mem then
    if C.keepMemL then none else some (C.base σL σR)
  else none

def rightMemory (C : Cut) : Nat := C.memRight.getD C.mem

/-- Where the left side is at the cut. -/
def pcLo (C : Cut) : Option Word := if C.retL then none else some C.pcL

/-- The unary facts assumed at the start of the cut's segment. -/
def uniFacts (C : Cut) : List Tm :=
  ((if C.retL then [] else C.uniL.filter (uniOk false)) ++ C.uniR.filter (uniOk true)).map
    (substHv (cutSide false C.pcLo C.regsL C.slotsL C.mem C.xregsL) (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory C.xregsR))

def memL (C : Cut) : Tm := cutMem C.slotsL C.mem
def memR (C : Cut) : Tm := cutMem C.slotsR C.rightMemory

def wf (C : Cut) : Bool :=
  C.vars.all (32 ≤ ·) && C.regsL.all (noHv ·.2) && C.regsR.all (noHv ·.2) && C.facts.all noHv &&
    noHv C.memL && noHv C.memR && (C.stepL || C.stepR) && (!C.retL || !C.stepL)
end Cut

def Cut.keepsEntryMemories (C : Cut) (X : Cert) : Bool :=
  X.entryMemR == 0 ||
    ((C.keepMemL || (C.mem != 0 && C.mem != X.entryMemR)) &&
      (C.keepMemR || (C.memRight != some 0 && C.memRight != some X.entryMemR)))

theorem Cut.memory_untouched {C : Cut} {X : Cert} (keep : C.keepsEntryMemories X = true)
    (splitEntry : X.entryMemR ≠ 0) (L R : Side) :
    C.memories L R 0 = none ∧ C.memories L R X.entryMemR = none := by
  simp only [keepsEntryMemories, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne] at keep
  rcases keep with impossible | ⟨left, right⟩
  · exact (splitEntry impossible).elim
  · rcases left with keepL | ⟨left0, leftR⟩ <;>
    rcases right with keepR | ⟨right0, rightR⟩
    · simp [memories, keepL, keepR]
    · simp [memories, keepL, right0, rightR]
    · simp [memories, keepR, Ne.symm left0, Ne.symm leftR]
    · simp [memories, right0, rightR, Ne.symm left0, Ne.symm leftR]

/-- Additional checks on existing path ends. Cuts check the transfer of a
relational invariant. Returns check the observations selected by the caller. -/
structure SegmentChecks where
  cut : Cut → List (Nat × Tm) → Side → Side → Path → Bool := fun _ _ _ _ _ => true
  final : Side → Side → Path → Bool

end NoCompiler.Rel
