import NoCompiler.Rel.Symbolic.Copy
import NoCompiler.Rel.Reorder.Unit
import NoCompiler.Rel.Symbolic.LemmaSound

/-!
Tools for the per-cell comparison of the reorder rule.

* `Tm.relabel`: rename variables, segment-start registers and memories (`relabel_eval`), so the
  two sides' explored terms live in one valuation (left on even, right on odd indices: `joint`).
* `agreeR`: a load from the right start memory at an address whose 8 bytes the path proves
  outside out ∪ zone reads the left start memory instead (`agreeR_eval`, given that the two start
  memories agree there), and so does a one-byte load at the compared cell `c` itself outside the
  zone (given that the two start memories agree at the cell: each side writes a cell only in its
  own visit).
-/
set_option linter.unusedSimpArgs false

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel

structure Lab where
  fw : Nat → Nat
  fh : Bool → Nat → Bool × Nat
  fm : Nat → Nat

def Tm.relabel (L : Lab) : Tm → Tm
  | .var i => .var (L.fw i)
  | .hv s r => .hv (L.fh s r).1 (L.fh s r).2
  | .lit x => .lit x
  | .rop op a b => .rop op (Tm.relabel L a) (Tm.relabel L b)
  | .rwop op a b => .rwop op (Tm.relabel L a) (Tm.relabel L b)
  | .uop op a => .uop op (Tm.relabel L a)
  | .sh op a n => .sh op (Tm.relabel L a) n
  | .shw op a n => .shw op (Tm.relabel L a) n
  | .ld op m a => .ld op (Tm.relabel L m) (Tm.relabel L a)
  | .uf k a b c => .uf k (Tm.relabel L a) (Tm.relabel L b) (Tm.relabel L c)
  | .b2w c => .b2w (Tm.relabel L c)
  | .blit b => .blit b
  | .br op a b => .br op (Tm.relabel L a) (Tm.relabel L b)
  | .bnot c => .bnot (Tm.relabel L c)
  | .ite c a b => .ite (Tm.relabel L c) (Tm.relabel L a) (Tm.relabel L b)
  | .mvar j => .mvar (L.fm j)
  | .st w m a v => .st w (Tm.relabel L m) (Tm.relabel L a) (Tm.relabel L v)

def Env.pull (L : Lab) (ρ : Env) : Env :=
  ⟨fun i => ρ.w (L.fw i), fun s r => ρ.h (L.fh s r).1 (L.fh s r).2, fun j => ρ.m (L.fm j), ρ.u⟩

theorem relabel_eval (L : Lab) (ρ : Env) : ∀ t : Tm, (Tm.relabel L t).eval ρ = t.eval (Env.pull L ρ) := by
  intro t
  induction t with
  | ite c a b ihc iha ihb => simp only [Tm.relabel, Tm.eval, ihc, iha, ihb]
  | _ => simp_all [Tm.relabel, Tm.eval, Env.pull]

/-- Left: even indices; right: odd, except the entry registers (`var i`, `i < 32`), which both
    sides share (they are equal: `pull_joint_R`). -/
def labL : Lab := ⟨fun i => 2 * i, fun s r => (s, 2 * r), fun j => 2 * j⟩
def labR : Lab := ⟨fun i => if i < 32 then 2 * i else 2 * i + 1, fun s r => (s, 2 * r + 1),
  fun j => 2 * j + 1⟩

/-- One valuation holding both. -/
def joint (ρa ρb : Env) : Env :=
  ⟨fun n => if n % 2 = 0 then ρa.w (n / 2) else ρb.w (n / 2),
   fun s n => if n % 2 = 0 then ρa.h s (n / 2) else ρb.h s (n / 2),
   fun n => if n % 2 = 0 then ρa.m (n / 2) else ρb.m (n / 2), ρa.u⟩

theorem pull_joint_L (ρa ρb : Env) : Env.pull labL (joint ρa ρb) = ρa := by
  cases ρa; simp only [Env.pull, joint, labL]; congr <;> funext <;> simp

theorem pull_joint_R (ρa ρb : Env) (hu : ρb.u = ρa.u) (hw : ∀ i < 32, ρb.w i = ρa.w i) :
    Env.pull labR (joint ρa ρb) = ρb := by
  cases ρb; simp only at hu hw; subst hu
  have o1 : ∀ i : Nat, (2 * i + 1) % 2 = 0 ↔ False := fun i => by simp [Nat.add_mod]
  have o2 : ∀ i : Nat, (2 * i + 1) / 2 = i := fun k => by simp [Nat.add_div]
  simp only [Env.pull, joint, labR, o1, o2, ite_false]
  congr 1
  funext i
  by_cases h : i < 32
  · simp [h, hw i h]
  · simp only [h, ite_false, o1, o2]

theorem relabelL_W (ρa ρb : Env) (t : Tm) : (Tm.relabel labL t).W (joint ρa ρb) = t.W ρa := by
  unfold Tm.W; rw [relabel_eval, pull_joint_L]

theorem relabelR_W (ρa ρb : Env) (hu : ρb.u = ρa.u) (hw : ∀ i < 32, ρb.w i = ρa.w i) (t : Tm) :
    (Tm.relabel labR t).W (joint ρa ρb) = t.W ρb := by
  unfold Tm.W; rw [relabel_eval, pull_joint_R _ _ hu hw]

theorem relabelL_B (ρa ρb : Env) (t : Tm) : (Tm.relabel labL t).B (joint ρa ρb) = t.B ρa := by
  unfold Tm.B; rw [relabel_eval, pull_joint_L]

theorem relabelR_B (ρa ρb : Env) (hu : ρb.u = ρa.u) (hw : ∀ i < 32, ρb.w i = ρa.w i) (t : Tm) :
    (Tm.relabel labR t).B (joint ρa ρb) = t.B ρb := by
  unfold Tm.B; rw [relabel_eval, pull_joint_R _ _ hu hw]

theorem relabelL_M (ρa ρb : Env) (t : Tm) : (Tm.relabel labL t).M (joint ρa ρb) = t.M ρa := by
  unfold Tm.M; rw [relabel_eval, pull_joint_L]

theorem relabelR_M (ρa ρb : Env) (hu : ρb.u = ρa.u) (hw : ∀ i < 32, ρb.w i = ρa.w i) (t : Tm) :
    (Tm.relabel labR t).M (joint ρa ρb) = t.M ρb := by
  unfold Tm.M; rw [relabel_eval, pull_joint_R _ _ hu hw]

/-! ## Loads that read agreeing bytes -/

theorem readLE_congr {m m' : Word → Byte} :
    ∀ (n : Nat) (a : Word), (∀ i, i < n → m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) →
      Machine.readLE m a n = Machine.readLE m' a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [Machine.readLE]
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := readLE_congr (m := m) (m' := m') n (a + 1) fun i hi => by
      have := h (i + 1) (by omega)
      have e : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : (1 : Word).toNat = 1 := rfl
        rw [this]; omega
      rw [e]; exact this
    rw [h0, ih]

theorem loadVal_congr (op : LdOp) {m m' : Word → Byte} (a : Word)
    (h : ∀ i, i < 8 → m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) :
    loadVal op m a = loadVal op m' a := by
  have r : ∀ n, n ≤ 8 → Machine.readLE m a n = Machine.readLE m' a n :=
    fun n hn => readLE_congr n a fun i hi => h i (by omega)
  cases op <;> simp only [loadVal, read64, read8, read16, read32, r 1 (by omega), r 2 (by omega),
    r 4 (by omega), r 8 (by omega)]

/-- A one-byte load reads one byte. -/
theorem loadVal_byte_congr {op : LdOp} (hop : op = .lbu ∨ op = .lb) {m m' : Word → Byte} {a : Word}
    (h : m a = m' a) : loadVal op m a = loadVal op m' a := by
  have r1 : Machine.readLE m a 1 = Machine.readLE m' a 1 :=
    readLE_congr 1 a fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using h
  rcases hop with rfl | rfl <;> simp only [loadVal, read8, r1]

/-- The addresses of the loads in a term. -/
def ldAddrs : Tm → List Tm
  | .ld _ m a => a :: (ldAddrs m ++ ldAddrs a)
  | .rop _ a b | .rwop _ a b | .br _ a b => ldAddrs a ++ ldAddrs b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => ldAddrs a
  | .uf _ a b c | .ite a b c | .st _ a b c => ldAddrs a ++ ldAddrs b ++ ldAddrs c
  | _ => []


/-- Evaluate a decision once per original load address. A transformed address
    outside the cache uses the same decision directly. -/
private def withAddressCache (inputs : List Tm) (f : Tm → α) : Tm → α :=
  let cache := (inputs.flatMap ldAddrs).eraseDups.map fun a =>
    (a, Thunk.mk (fun _ => f a))
  fun a => match cache.find? (fun entry => entry.1 == a) with
    | some entry => entry.2.get
    | none => f a

private theorem withAddressCache_eq (inputs : List Tm) (f : Tm → α) :
    withAddressCache inputs f = f := by
  funext a
  unfold withAddressCache
  split
  · rename_i entry he
    have hm := List.mem_of_find?_eq_some he
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hm
    have h := List.find?_some he
    have e : u = a := beq_iff_eq.1 h
    subst u
    rfl
  · rfl

/-! ## The rewrite -/

section
variable (dec : Path → Tm → Option Bool) (P : Path) (outT lenT spT : Tm) (z : Nat) (mR mL : Nat)
  (c : Tm)

/-- A non-wrapping load lies entirely before a non-wrapping output interval. -/
private def belowOutput8 (a : Tm) : Bool :=
  let last := Tm.rop .add a (.lit 7)
  let simple := P.filter (fun q => !isDisj q)
  z == 0 &&
    decFast simple (NLemma.ltT last outT) == some true &&
    decFast simple (NLemma.leT a last) == some true &&
    decFast simple (NLemma.leT outT (.rop .add outT lenT)) == some true

private def outside8ByByte (a : Tm) : Bool :=
  let outEnd := Tm.rop .add outT lenT
  -- This query is independent of the byte offset and is only needed on the second path.
  let noWrap : Thunk Bool := ⟨fun _ => dec P (NLemma.leT outT outEnd) == some true⟩
  (List.range 8).all fun i =>
    let y := Tm.rop .add a (.lit (BitVec.ofNat 64 i))
    (dec P (NLemma.leT lenT (.rop .sub y outT)) == some true ||
      noWrap.get && dec P (NLemma.leT outEnd y) == some true) &&
      (z == 0 || dec P (NLemma.leT (.lit (BitVec.ofNat 64 z))
        (.rop .sub y (.rop .sub spT (.lit (BitVec.ofNat 64 z))))) == some true)

/-- The 8 bytes at `a` are outside out ∪ zone (the zone: `z` bytes below `spT`). -/
def outside8 (a : Tm) : Bool :=
  belowOutput8 P outT lenT z a || outside8ByByte dec P outT lenT spT z a

/-- A byte load needs agreement only at its address. -/
private def outsideByte (a : Tm) : Bool :=
  dec P (NLemma.leT lenT (.rop .sub a outT)) == some true &&
    (z == 0 || dec P (NLemma.leT (.lit (BitVec.ofNat 64 z))
      (.rop .sub a (.rop .sub spT (.lit (BitVec.ofNat 64 z))))) == some true)

/-- A one-byte load at the cell `c`, outside the zone. -/
def cellByte (op : LdOp) (a : Tm) : Bool :=
  (op == .lbu || op == .lb) && norm a == norm c &&
    (z == 0 || dec P (NLemma.leT (.lit (BitVec.ofNat 64 z))
      (.rop .sub a (.rop .sub spT (.lit (BitVec.ofNat 64 z))))) == some true)

private def agreeUsing (byteOutside outside : Tm → Bool) : Tm → Tm
  | .ld op (.mvar j) a =>
    let a' := agreeUsing byteOutside outside a
    -- A load of the current byte can use cell agreement without a range query.
    if j == mR && ((cellByte dec P spT z c op a' ||
        ((op == .lbu || op == .lb) && byteOutside a')) || outside a') then
      .ld op (.mvar mL) a' else .ld op (.mvar j) a'
  | .ld op m a => .ld op (agreeUsing byteOutside outside m) (agreeUsing byteOutside outside a)
  | .rop op a b => .rop op (agreeUsing byteOutside outside a) (agreeUsing byteOutside outside b)
  | .rwop op a b => .rwop op (agreeUsing byteOutside outside a) (agreeUsing byteOutside outside b)
  | .uop op a => .uop op (agreeUsing byteOutside outside a)
  | .sh op a n => .sh op (agreeUsing byteOutside outside a) n
  | .shw op a n => .shw op (agreeUsing byteOutside outside a) n
  | .uf k a b c => .uf k (agreeUsing byteOutside outside a) (agreeUsing byteOutside outside b) (agreeUsing byteOutside outside c)
  | .b2w c => .b2w (agreeUsing byteOutside outside c)
  | .br op a b => .br op (agreeUsing byteOutside outside a) (agreeUsing byteOutside outside b)
  | .bnot c => .bnot (agreeUsing byteOutside outside c)
  | .ite c a b => .ite (agreeUsing byteOutside outside c) (agreeUsing byteOutside outside a) (agreeUsing byteOutside outside b)
  | .st w m a v => .st w (agreeUsing byteOutside outside m) (agreeUsing byteOutside outside a) (agreeUsing byteOutside outside v)
  | t => t


def agreeR (t : Tm) : Tm :=
  agreeUsing dec P spT z mR mL c (withAddressCache [t] (outsideByte dec P outT lenT spT z))
    (withAddressCache [t] (outside8 dec P outT lenT spT z)) t

end

theorem sub_ge {o l y : Word} (h1 : o.toNat ≤ (evalR .add o l).toNat)
    (h2 : (evalR .add o l).toNat ≤ y.toNat) : l.toNat ≤ (evalR .sub y o).toNat := by
  simp only [evalR] at *
  bv_omega

private theorem belowOutput8_sound {P : Path} {ρ : Env} (hP : P.Holds ρ)
    {a outT lenT : Tm} {z : Nat}
    (h : belowOutput8 P outT lenT z a = true) {i : Nat} (hi : i < 8) :
    z = 0 ∧ (lenT.W ρ).toNat ≤ (a.W ρ + BitVec.ofNat 64 i - outT.W ρ).toNat := by
  simp only [belowOutput8, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hz, hb⟩, ha⟩, hc⟩ := h
  have hSimple : Path.Holds ρ (P.filter (fun q => !isDisj q)) :=
    fun q hq => hP q (List.mem_filter.1 hq).1
  have ha' := decFast_sound ρ _ _ true ha hSimple
  have hb' := decFast_sound ρ _ _ true hb hSimple
  have hc' := decFast_sound ρ _ _ true hc hSimple
  rw [NLemma.leT_B, decide_eq_true_eq, Tm.W_rop, Tm.W_lit, evalR] at ha'
  rw [NLemma.ltT_B, decide_eq_true_eq, Tm.W_rop, Tm.W_lit, evalR] at hb'
  rw [NLemma.leT_B, decide_eq_true_eq, Tm.W_rop, evalR] at hc'
  refine ⟨hz, ?_⟩
  have hi' : (BitVec.ofNat 64 i).toNat < 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  bv_omega

private theorem agreeUsing_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) {outT lenT spT : Tm} {z : Nat} {mR mL : Nat} (hz : z < 2 ^ 64)
    (hag : ∀ y : Word, (lenT.W ρ).toNat ≤ (y - outT.W ρ).toNat →
      z ≤ (y - (spT.W ρ - BitVec.ofNat 64 z)).toNat → ρ.m mR y = ρ.m mL y)
    {c : Tm} (hagc : z ≤ (c.W ρ - (spT.W ρ - BitVec.ofNat 64 z)).toNat →
      ρ.m mR (c.W ρ) = ρ.m mL (c.W ρ)) :
    ∀ t, (agreeUsing dec P spT z mR mL c (outsideByte dec P outT lenT spT z) (outside8 dec P outT lenT spT z) t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | ld op m a ihm iha =>
    cases m with
    | mvar j =>
      simp only [agreeUsing]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨hj, (hcb | ⟨hop, hbyte⟩) | ho⟩ := hc
        · simp only [Tm.eval, iha]
          rw [hj]
          have ha' : (agreeUsing dec P spT z mR mL c (outsideByte dec P outT lenT spT z) (outside8 dec P outT lenT spT z) a).W ρ = a.W ρ := by unfold Tm.W; rw [iha]
          unfold cellByte at hcb
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcb
          obtain ⟨⟨hop, hac⟩, hz'⟩ := hcb
          have hcW : c.W ρ = a.W ρ := by
            rw [← norm_W ρ c, ← hac, norm_W]
            exact ha'
          have hzc : z ≤ (c.W ρ - (spT.W ρ - BitVec.ofNat 64 z)).toNat := by
            rcases hz' with hz0 | hz1
            · subst hz0; exact Nat.zero_le _
            have h := hdec ρ P _ true hz1 hP
            rw [NLemma.leT_B, decide_eq_true_eq] at h
            change (BitVec.ofNat 64 z).toNat ≤ (evalR .sub ((agreeUsing dec P spT z mR mL c (outsideByte dec P outT lenT spT z) (outside8 dec P outT lenT spT z) a).W ρ)
              (evalR .sub (spT.W ρ) (BitVec.ofNat 64 z))).toNat at h
            rw [ha', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz] at h
            rw [hcW]; exact h
          have e := hagc hzc
          rw [hcW] at e
          exact congrArg _ (loadVal_byte_congr hop e.symm)
        · simp only [Tm.eval, iha]
          rw [hj]
          have ha' : (agreeUsing dec P spT z mR mL c
              (outsideByte dec P outT lenT spT z) (outside8 dec P outT lenT spT z) a).W ρ =
              a.W ρ := by unfold Tm.W; rw [iha]
          let addr := agreeUsing dec P spT z mR mL c
            (outsideByte dec P outT lenT spT z) (outside8 dec P outT lenT spT z) a
          change (dec P (NLemma.leT lenT (.rop .sub addr outT)) == some true &&
            (z == 0 || dec P (NLemma.leT (.lit (BitVec.ofNat 64 z))
              (.rop .sub addr (.rop .sub spT (.lit (BitVec.ofNat 64 z))))) == some true)) = true at hbyte
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbyte
          obtain ⟨hout, hzone⟩ := hbyte
          have h0 := hdec ρ P _ true hout hP
          rw [NLemma.leT_B, decide_eq_true_eq, Tm.W_rop, evalR, ha'] at h0
          have h1 : z ≤ (a.W ρ - (spT.W ρ - BitVec.ofNat 64 z)).toNat := by
            rcases hzone with hz0 | h
            · subst hz0; exact Nat.zero_le _
            have h := hdec ρ P _ true h hP
            simp only [NLemma.leT_B, Tm.W_rop, Tm.W_lit, evalR] at h
            have h := of_decide_eq_true h
            change (BitVec.ofNat 64 z).toNat ≤ (addr.W ρ - (spT.W ρ - BitVec.ofNat 64 z)).toNat at h
            rw [show addr.W ρ = a.W ρ from ha', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz] at h
            exact h
          exact congrArg _ (loadVal_byte_congr hop (hag _ h0 h1).symm)
        · simp only [Tm.eval, iha]
          rw [hj]
          have ha' : (agreeUsing dec P spT z mR mL c (outsideByte dec P outT lenT spT z) (outside8 dec P outT lenT spT z) a).W ρ = a.W ρ := by unfold Tm.W; rw [iha]
          let addr := agreeUsing dec P spT z mR mL c (outsideByte dec P outT lenT spT z) (outside8 dec P outT lenT spT z) a
          change (belowOutput8 P outT lenT z addr ||
            outside8ByByte dec P outT lenT spT z addr) = true at ho
          rcases Bool.or_eq_true_iff.1 ho with hbelow | ho
          · refine congrArg _ (loadVal_congr op _ fun i hi => (hag _ ?_ ?_).symm)
            · have hb := (belowOutput8_sound hP hbelow hi).2
              rw [ha'] at hb
              exact hb
            · rw [(belowOutput8_sound hP hbelow hi).1]
              exact Nat.zero_le _
          · refine congrArg _ (loadVal_congr op _ fun i hi => (hag _ ?_ ?_).symm)
            · have this := List.all_eq_true.1 ho i (List.mem_range.2 hi)
              simp only [Thunk.get, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
              rcases this.1 with h1 | ⟨h1, h2⟩
              · have h := hdec ρ P _ true h1 hP
                rw [NLemma.leT_B, decide_eq_true_eq] at h
                change _ ≤ (evalR .sub (evalR .add ((agreeUsing dec P spT z mR mL c (outsideByte dec P outT lenT spT z) (outside8 dec P outT lenT spT z) a).W ρ)
                  (BitVec.ofNat 64 i)) (outT.W ρ)).toNat at h
                rw [ha'] at h; exact h
              · have g1 := hdec ρ P _ true h1 hP
                have g2 := hdec ρ P _ true h2 hP
                rw [NLemma.leT_B, decide_eq_true_eq] at g1 g2
                change (outT.W ρ).toNat ≤ (evalR .add (outT.W ρ) (lenT.W ρ)).toNat at g1
                change (evalR .add (outT.W ρ) (lenT.W ρ)).toNat ≤ (evalR .add
                  ((agreeUsing dec P spT z mR mL c (outsideByte dec P outT lenT spT z) (outside8 dec P outT lenT spT z) a).W ρ) (BitVec.ofNat 64 i)).toNat at g2
                rw [ha'] at g2
                exact sub_ge g1 g2
            · have this := List.all_eq_true.1 ho i (List.mem_range.2 hi)
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
              rcases this.2 with hz0 | hz1
              · subst hz0; exact Nat.zero_le _
              have h := hdec ρ P _ true hz1 hP
              rw [NLemma.leT_B, decide_eq_true_eq] at h
              change (BitVec.ofNat 64 z).toNat ≤ (evalR .sub (evalR .add
                ((agreeUsing dec P spT z mR mL c (outsideByte dec P outT lenT spT z) (outside8 dec P outT lenT spT z) a).W ρ) (BitVec.ofNat 64 i))
                (evalR .sub (spT.W ρ) (BitVec.ofNat 64 z))).toNat at h
              rw [ha', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz] at h; exact h
      · simp only [Tm.eval, iha]
    | _ => simp_all [agreeUsing, Tm.eval]
  | ite c a b ihc iha ihb => simp only [agreeUsing, Tm.eval, ihc, iha, ihb]
  | _ => simp_all [agreeUsing, Tm.eval]

theorem agreeR_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) {outT lenT spT : Tm} {z : Nat} {mR mL : Nat} (hz : z < 2 ^ 64)
    (hag : ∀ y : Word, (lenT.W ρ).toNat ≤ (y - outT.W ρ).toNat →
      z ≤ (y - (spT.W ρ - BitVec.ofNat 64 z)).toNat → ρ.m mR y = ρ.m mL y)
    {c : Tm} (hagc : z ≤ (c.W ρ - (spT.W ρ - BitVec.ofNat 64 z)).toNat →
      ρ.m mR (c.W ρ) = ρ.m mL (c.W ρ)) :
    ∀ t, (agreeR dec P outT lenT spT z mR mL c t).eval ρ = t.eval ρ := by
  intro t
  unfold agreeR
  simp only [withAddressCache_eq]
  exact agreeUsing_eval hdec hP hz hag hagc t

/-! ### Address canonicalization

Loads whose address the path proves equal to a candidate address are rewritten to load at the
candidate, so that the two sides' loads of one byte get one normal form. -/


section
variable (dec : Path → Tm → Option Bool) (P : Path) (cands : List Tm)

/-- Check affine equalities without a full path search where the linear tier suffices. -/
def pickEq (a c : Tm) : Bool :=
  c == a || (!differentLowNibble a c && (match decLin P (eqT a c) with
    | some b => b
    | none => dec P (eqT a c) == some true))

def pickAddr (a : Tm) : Tm :=
  match cands.find? (pickEq dec P a) with
  | some c => c
  | none => a

private def canonUsing (pick : Tm → Tm) : Tm → Tm
  | .ld op m a => .ld op (canonUsing pick m) (pick (canonUsing pick a))
  | .rop op a b => .rop op (canonUsing pick a) (canonUsing pick b)
  | .rwop op a b => .rwop op (canonUsing pick a) (canonUsing pick b)
  | .uop op a => .uop op (canonUsing pick a)
  | .sh op a n => .sh op (canonUsing pick a) n
  | .shw op a n => .shw op (canonUsing pick a) n
  | .uf k a b c => .uf k (canonUsing pick a) (canonUsing pick b) (canonUsing pick c)
  | .b2w c => .b2w (canonUsing pick c)
  | .br op a b => .br op (canonUsing pick a) (canonUsing pick b)
  | .bnot c => .bnot (canonUsing pick c)
  | .ite c a b => .ite (canonUsing pick c) (canonUsing pick a) (canonUsing pick b)
  | .st w m a v => .st w (canonUsing pick m) (pick (canonUsing pick a)) (canonUsing pick v)
  | t => t

/-- Share decisions for addresses that recur in the input terms. -/
def canonWithInputs (inputs : List Tm) : Tm → Tm :=
  canonUsing (withAddressCache inputs (pickAddr dec P cands))

def canon (t : Tm) : Tm := canonWithInputs dec P cands [t] t

end

theorem pickAddr_W {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (cands : List Tm) (a : Tm) : (pickAddr dec P cands a).W ρ = a.W ρ := by
  unfold pickAddr
  split
  · rename_i c hc
    have hp := List.find?_some hc
    unfold pickEq at hp
    simp only [Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with rfl | hp
    · rfl
    · have hp := (Bool.and_eq_true_iff.1 hp).2
      have he : (eqT a c).B ρ = true := by
        split at hp
        · rename_i b hb
          subst b
          exact decLin_sound ρ P _ true hb hP
        · exact hdec ρ P _ true (beq_iff_eq.1 hp) hP
      rw [eqT_B] at he
      exact (by simpa using he : a.W ρ = c.W ρ).symm
  · rfl

private theorem canonUsing_eval {pick : Tm → Tm} {ρ : Env}
    (hp : ∀ a, (pick a).W ρ = a.W ρ) : ∀ t, (canonUsing pick t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | ld op m a ihm iha =>
    have ha : (pick (canonUsing pick a)).W ρ = a.W ρ := by
      rw [hp]; unfold Tm.W; rw [iha]
    have hm : (canonUsing pick m).M ρ = m.M ρ := by unfold Tm.M; rw [ihm]
    simp only [canonUsing, Tm.eval]
    unfold Tm.W at ha; unfold Tm.M at hm
    rw [ha, hm]
  | st w m a v ihm iha ihv =>
    have ha : (pick (canonUsing pick a)).W ρ = a.W ρ := by
      rw [hp]; unfold Tm.W; rw [iha]
    simp only [canonUsing, Tm.eval, ihm, ihv]
    unfold Tm.W at ha
    rw [ha]
  | ite c a b ihc iha ihb => simp only [canonUsing, Tm.eval, ihc, iha, ihb]
  | _ => simp_all [canonUsing, Tm.eval]

theorem canonWithInputs_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {P : Path} {ρ : Env} (hP : P.Holds ρ) (cands inputs : List Tm) (t : Tm) :
    (canonWithInputs dec P cands inputs t).eval ρ = t.eval ρ := by
  unfold canonWithInputs
  apply canonUsing_eval
  intro a
  rw [withAddressCache_eq, pickAddr_W hdec hP]

theorem canon_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (cands : List Tm) (t : Tm) : (canon dec P cands t).eval ρ = t.eval ρ :=
  canonWithInputs_eval hdec hP cands [t] t

end NoCompiler.Rel.Reorder
