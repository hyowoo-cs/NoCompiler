import Std.Tactic.BVDecide
import NoCompiler.ISA.AArch64.Rel.SoundVecShift

/-!
`ushl`/`sshl` by a register (`vShlReg`): upstream's lane function (`shlF`, the lambda of
`simdThreeSame` opcode `01000`) restated in bit-vector operations, the lane term's value
(`shlRegT_W`), the two equal for 8-, 16- and 32-bit lanes (`shl_lane`, `bv_decide`).
-/
namespace NoCompiler.ISA.AArch64.Rel
open NoCompiler.Rel Arm64

/-- Upstream's lane function (`execInst`, `simdThreeSame` opcode `01000`). -/
def shlF (u : Bool) (esize : Nat) (a b : BitVec 128) : BitVec 128 :=
  let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
  let shByte : BitVec 8 := b.truncate 8
  let shInt : Int := shByte.toInt
  if shInt >= 0 then
    let amt := shInt.toNat
    if amt >= esize then 0#128 else (a <<< amt) &&& laneMask
  else
    let amt := (-shInt).toNat
    if u || !a.getLsbD (esize - 1) then
      if amt >= esize then 0#128 else a >>> amt
    else
      if amt >= esize then laneMask
      else ((a >>> amt) ||| (laneMask <<< (esize - amt))) &&& laneMask

/-- The value of `shlRegT u e a b` (`shlRegT_W`). -/
def shlW (u : Bool) (e : Nat) (x y : Word) : Word :=
  let mask : Word := BitVec.ofNat 64 (2 ^ e - 1)
  let b8 := y &&& 0xff#64
  let n := (0#64 - y) &&& 0xff#64
  let L := bif b8.ult (BitVec.ofNat 64 e) then (x <<< (b8.toNat % 64)) &&& mask else 0#64
  let R := if u then (bif n.ult (BitVec.ofNat 64 e) then x >>> (n.toNat % 64) else 0#64)
    else ((((x <<< (64 - e)).sshiftRight (64 - e)).sshiftRight
      ((bif n.ult 64#64 then n else 63#64).toNat % 64)) &&& mask)
  bif (y &&& 0x80#64) != 0#64 then R else L

theorem shlF_bv (u : Bool) (e : Nat) (a b : BitVec 128) : shlF u e a b =
    (let laneMask : BitVec 128 := (1#128 <<< e) - 1#128
     let s8 : BitVec 8 := b.truncate 8
     if s8.msb = false then
       (if s8.toNat ≥ e then 0#128 else (a <<< s8.toNat) &&& laneMask)
     else
       let amt := (0#8 - s8).toNat
       if u || !a.getLsbD (e - 1) then
         if amt >= e then 0#128 else a >>> amt
       else
         if amt >= e then laneMask
         else ((a >>> amt) ||| (laneMask <<< (e - amt))) &&& laneMask) := by
  unfold shlF
  simp only
  generalize hs : b.truncate 8 = s8
  cases hm : s8.msb
  · have ht : s8.toInt = s8.toNat := by rw [BitVec.toInt_eq_msb_cond, hm]; rfl
    rw [ht]
    simp
  · have h128 : s8.toNat ≥ 128 := by
      have := BitVec.msb_eq_true_iff_two_mul_ge (x := s8) |>.mp hm; omega
    have hlt := s8.isLt
    have ht : s8.toInt = (s8.toNat : Int) - 256 := by rw [BitVec.toInt_eq_msb_cond, hm, if_pos rfl]; rfl
    have h1 : (0#8 - s8).toNat = 256 - s8.toNat := by
      rw [BitVec.toNat_sub]
      show (2 ^ 8 - s8.toNat + 0) % 2 ^ 8 = _
      omega
    have hamt : (-((s8.toNat : Int) - 256)).toNat = (0#8 - s8).toNat := by rw [h1]; omega
    rw [ht, if_neg (by omega), hamt, if_neg (show ¬ (true = false) by decide)]

theorem ofNat_mod_eq (Z : BitVec 128) (e : Nat) (he : e ≤ 64) :
    BitVec.ofNat 64 (Z.toNat % 2 ^ e) = (Z.setWidth e).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have : Z.toNat % 2 ^ e < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) he)
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt this]

theorem ge_bv (k : BitVec 8) {e : Nat} (he : e < 256) : (k.toNat ≥ e) = (BitVec.ofNat 8 e ≤ k) := by
  apply propext; rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]

theorem sub_bv (k : BitVec 8) {e : Nat} (he : e < 256) (h : ¬ k.toNat ≥ e) :
    e - k.toNat = (BitVec.ofNat 8 e - k).toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he]
  have := k.isLt; omega

/-- `shlF`, all in bit-vector operations. -/
theorem shlF_bv2 (u : Bool) {e : Nat} (he : e < 256) (a b : BitVec 128) : shlF u e a b =
    (let M : BitVec 128 := (1#128 <<< e) - 1#128
     let s8 : BitVec 8 := b.truncate 8
     let n8 := 0#8 - s8
     if s8.msb = false then (if BitVec.ofNat 8 e ≤ s8 then 0#128 else (a <<< s8) &&& M)
     else if u || !a.getLsbD (e - 1) then (if BitVec.ofNat 8 e ≤ n8 then 0#128 else a >>> n8)
     else if BitVec.ofNat 8 e ≤ n8 then M
     else ((a >>> n8) ||| (M <<< (BitVec.ofNat 8 e - n8))) &&& M) := by
  rw [shlF_bv]
  simp only [ge_bv _ he]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rename_i h
        simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
        rw [← sub_bv _ he (by rw [ge_bv _ he]; exact h)]

theorem and63 (k : BitVec 64) : k.toNat % 64 = (k &&& 63#64).toNat := by
  rw [BitVec.toNat_and]
  show _ = k.toNat &&& (2 ^ 6 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem shl_lane (u : Bool) {e : Nat} (he : e = 8 ∨ e = 16 ∨ e = 32) (x y : BitVec 64)
    (hx : x.toNat < 2 ^ e) (hy : y.toNat < 2 ^ e) :
    shlW u e x y = BitVec.ofNat 64 ((shlF u e (x.setWidth 128) (y.setWidth 128)).toNat % 2 ^ e) := by
  rw [shlF_bv2 u (by omega), ofNat_mod_eq _ _ (by omega)]
  have h64 : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hx' : x < BitVec.ofNat 64 (2 ^ e) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; exact hx
  have hy' : y < BitVec.ofNat 64 (2 ^ e) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; exact hy
  clear hx hy h64
  rcases he with rfl | rfl | rfl
  all_goals
    simp only [shlW, and63, ← BitVec.shiftLeft_eq', ← BitVec.ushiftRight_eq', ← BitVec.sshiftRight_eq']
    cases u <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte] <;> bv_decide

theorem W_ite' (ρ : Env) (c a b : Tm) : (Tm.ite c a b).W ρ = bif c.B ρ then a.W ρ else b.W ρ := by
  unfold Tm.W Tm.B
  show (if (c.eval ρ).B = true then a.eval ρ else b.eval ρ).W = _
  cases (c.eval ρ).B <;> rfl

theorem shlRegT_W (ρ : Env) (u : Bool) (e : Nat) (a b : Tm) :
    (shlRegT u e a b).W ρ = shlW u e (a.W ρ) (b.W ρ) := by
  cases u <;> simp only [shlRegT, shlW, W_ite', Tm.W_rop, Tm.W_lit, Tm.B_br, Tm.W_sh, evalR, evalSh,
    evalBr, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem exec_shl (q u : Bool) (size : BitVec 2) (rm rn rd : BitVec 5) (s : Arm64.State)
    (hs : size ≠ 3#2) :
    exec (.simdThreeSame q u size rm 0b01000#5 rn rd) s =
      (s.writeVReg128 rd (zipSimdLanes q (8 <<< size.toNat) (s.readVReg128 rn) (s.readVReg128 rm)
        (shlF u (8 <<< size.toNat)))).advancePC := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hs
    | (cases q <;> cases u <;> rfl)

end NoCompiler.ISA.AArch64.Rel
