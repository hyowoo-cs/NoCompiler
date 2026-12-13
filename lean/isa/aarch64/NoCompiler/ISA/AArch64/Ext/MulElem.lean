import Arm64.Trusted.ISA.Eval

/-
Integer vector multiply by element (Armv8.0-A AdvSIMD, "vector x indexed element"), which
upstream's vendored ISA does not decode: `MUL`, `MLA`, `MLS` (`Vd.4h/8h/2s/4s`) and the widening
`SMULL`/`UMULL`, `SMLAL`/`UMLAL`, `SMLSL`/`UMLSL` and their `2` forms (`Vd.4s ← Vn.4h/8h`,
`Vd.2d ← Vn.2s/4s`), each times one lane `Vm.h[i]` / `Vm.s[i]`. Part of nocompiler's extension
layer (docs/implementation/isa.md), written in upstream's terms (`Arm64.State`, its vector
register file). Part of the trusted base of an AArch64 result.

Encoding (Arm ARM C4.1.95 "Advanced SIMD vector x indexed element"):

    0 Q U 01111 size L M Rm opcode H 0 Rn Rd

    size = 01 (16-bit elements): index = H:L:M (0 to 7), m = Rm (v0 to v15)
    size = 10 (32-bit elements): index = H:L   (0 to 3), m = M:Rm (v0 to v31)
    opcode U=0: 1000 MUL, 0010 SMLAL, 0110 SMLSL, 1010 SMULL
    opcode U=1: 0000 MLA, 0100 MLS, 0010 UMLAL, 0110 UMLSL, 1010 UMULL

The other opcodes of the class (saturating doubling, `SQRDMLAH`, floating point, and `SDOT`/`UDOT`,
which is `Ext/Dot.lean`) and sizes 00 and 11 are not decoded here.

Pseudocode: `element2 = Elem[Vm, index, esize]`.
* `MUL`/`MLA`/`MLS` (`datasize = Q ? 128 : 64`): for each `esize` lane `e`,
  `product = (Elem[Vn, e] * element2)<esize-1:0>`, `Vd[e] = product`, `Vd[e] + product` or
  `Vd[e] - product` (modulo 2^esize); `V[d] = result` writes `datasize` bits (Q = 0 zeroes the
  upper half).
* long forms: `operand1 = Vpart[n, Q]` (the low or, for the `2` forms, high 64 bits of `Vn`); for
  each `esize` lane `e` of it, `product = Int(Elem[operand1, e], U) * Int(element2, U)` (signed
  for `S…`, unsigned for `U…`), and the `2·esize` lane `e` of `Vd` becomes `product`,
  `Vd[e] + product` or `Vd[e] - product` modulo 2^(2·esize); all 128 bits are written.
-/
namespace NoCompiler.ISA.AArch64.Ext.MulElem
open Arm64

/-- What is done with the product. -/
inductive Acc where
  | set | add | sub
  deriving DecidableEq, Repr

structure Instr where
  /-- The widening (long) forms `S/UMULL`, `S/UMLAL`, `S/UMLSL` rather than `MUL`/`MLA`/`MLS`. -/
  long : Bool
  /-- The long forms' `U` (unsigned products); `false` for `MUL`/`MLA`/`MLS`. -/
  unsigned : Bool
  acc : Acc
  /-- `Q`: 128-bit `MUL`/`MLA`/`MLS`, or the `2` (upper half) long forms. -/
  q : Bool
  /-- 32-bit elements (`size = 10`) rather than 16-bit (`size = 01`). -/
  wide : Bool
  rd : BitVec 5
  rn : BitVec 5
  rm : BitVec 5
  index : Fin 8
  deriving DecidableEq, Repr

/-- The encoding above; `none` for every other word. -/
def decode (w : BitVec 32) : Option Instr :=
  if w &&& 0x9F000400#32 != 0x0F000000#32 then none else
  let q := w.getLsbD 30
  let u := w.getLsbD 29
  let size := w.extractLsb' 22 2
  let opc := w.extractLsb' 12 4
  let l : Nat := if w.getLsbD 21 then 1 else 0
  let mb : Nat := if w.getLsbD 20 then 1 else 0
  let h : Nat := if w.getLsbD 11 then 1 else 0
  let rd := w.extractLsb' 0 5
  let rn := w.extractLsb' 5 5
  let kind : Option (Bool × Acc) :=
    if opc == 0b1000#4 && !u then some (false, .set)
    else if opc == 0b0000#4 && u then some (false, .add)
    else if opc == 0b0100#4 && u then some (false, .sub)
    else if opc == 0b1010#4 then some (true, .set)
    else if opc == 0b0010#4 then some (true, .add)
    else if opc == 0b0110#4 then some (true, .sub)
    else none
  match kind with
  | none => none
  | some (long, acc) =>
    if size == 0b01#2 then
      some { long, unsigned := long && u, acc, q, wide := false, rd, rn,
             rm := (w.extractLsb' 16 4).zeroExtend 5,
             index := ⟨(4 * h + 2 * l + mb) % 8, Nat.mod_lt _ (by decide)⟩ }
    else if size == 0b10#2 then
      some { long, unsigned := long && u, acc, q, wide := true, rd, rn,
             rm := w.extractLsb' 16 5,
             index := ⟨(2 * h + l) % 8, Nat.mod_lt _ (by decide)⟩ }
    else none

/-- The element size in bits. -/
def esize (i : Instr) : Nat := if i.wide then 32 else 16

/-- A lane (upstream's `getSimdLane`: the `esz` bits at `esz·e`) as an integer: unsigned, or
    signed (its `esz` bits read as two's complement). -/
def int (unsigned : Bool) (esz : Nat) (x : BitVec 128) : Int :=
  if unsigned then (x.toNat : Int) else (x.setWidth esz).toInt

/-- What is done with the product: the product alone, or added to / subtracted from the old lane
    (the modulus is applied when the lane is written). -/
def accum (a : Acc) (old p : Int) : Int :=
  match a with
  | .set => p
  | .add => old + p
  | .sub => old - p

/-- `n` lanes of `w` bits, lane `e` the low `w` bits of `g e`; the bits above them zero. The loop
    of upstream's `zipSimdLanes`. -/
def lanes (w n : Nat) (g : Nat → BitVec 128) : BitVec 128 :=
  (List.range' 0 n).foldl (fun acc e => acc ||| ((g e &&& ((1#128 <<< w) - 1#128)) <<< (e * w))) 0#128

/-- The new value of `Vd`. Long forms: `operand1 = Vpart[n, Q]`, whose lane `e` is lane `e` of
    `Vn` (lane `e + 64/esize` for the `2` forms); `2·esize`-bit result lanes, all 128 bits written.
    Otherwise `esize`-bit lanes over `datasize` bits, the product taken modulo `2^esize`. -/
def result (i : Instr) (n m d : BitVec 128) : BitVec 128 :=
  let esz := esize i
  let el2 := getSimdLane m esz i.index.val
  if i.long then
    let hi := if i.q then 64 / esz else 0
    lanes (2 * esz) (64 / esz) fun e =>
      BitVec.ofInt 128 (accum i.acc (getSimdLane d (2 * esz) e).toNat
        (int i.unsigned esz (getSimdLane n esz (e + hi)) * int i.unsigned esz el2))
  else
    lanes esz ((if i.q then 128 else 64) / esz) fun e =>
      BitVec.ofInt 128 (accum i.acc (getSimdLane d esz e).toNat
        ((getSimdLane n esz e).toNat * el2.toNat))

/-- Execute: write `Vd`, advance the pc. Nothing else changes (no flags, no FPSR, no memory). -/
def exec (i : Instr) (s : State) : State :=
  (s.writeVReg128 i.rd (result i (s.readVReg128 i.rn) (s.readVReg128 i.rm) (s.readVReg128 i.rd))).advancePC

end NoCompiler.ISA.AArch64.Ext.MulElem
