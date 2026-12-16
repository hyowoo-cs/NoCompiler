import NoCompiler.Rel.Certificate
import NoCompiler.Rel.Symbolic.DecSound

/-!
# Lemmas of the relational checker's terms

Memory comparison, cut valuations and path decisions (`resolveP`, `simpP`, `eqUnder`), for any
machine. RV64's observation (`ObsFrom`) and unary cut facts (`Cert.UniFrom`) are in
`ISA/RV64/Rel/Checker/Uni.lean`. The segment induction itself is the
generic one (`Rel/Gen/Sound.lean`), instantiated for RV64 in `Rel/Main.lean`.
-/
namespace NoCompiler.Rel

/-! ## Memory -/

theorem M_of_not_stores (ρ : Env) (x : Word) : ∀ T : Tm,
    (∀ p ∈ stores T, p.2 ≤ (x - p.1.W ρ).toNat) → T.M ρ x = (base T).M ρ x
  | .st w m a v, h => by
    simp only [stores, List.mem_cons, forall_eq_or_imp] at h
    simp only [Tm.M_st, base]
    rw [writeLE_other _ _ _ _ _ h.1]
    exact M_of_not_stores ρ x m h.2
  | .var _, _ | .hv .., _ | .lit _, _ | .rop .., _ | .rwop .., _ | .uop .., _ | .sh .., _
  | .shw .., _ | .ld .., _ | .b2w _, _ | .blit _, _ | .br .., _ | .bnot _, _ | .mvar _, _
  | .ite .., _ | .uf .., _ => by
    simp [base]

theorem byteAt_W (ρ : Env) (M a : Tm) (i : Nat) :
    (byteAt M a i).W ρ = read8 (M.M ρ) (a.W ρ + BitVec.ofNat 64 i) := by
  rw [byteAt, nf_W]; simp [nf_W, evalR, loadVal]

theorem eq_of_read8 {m m' : Mem} {y : Word} (h : read8 m y = read8 m' y) : m y = m' y := by
  unfold read8 readLE at h
  have h1 := congrArg BitVec.toNat h
  simp only [readLE, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat] at h1
  have := (m y).isLt; have := (m' y).isLt
  apply BitVec.eq_of_toNat_eq; omega

def zoneRegion (sp : Word) (z : Nat) : Region := ⟨sp - BitVec.ofNat 64 z, z⟩

theorem inZone_sound (ρ : Env) {z : Nat} {a : Tm} {w : Nat} (h : inZone z a w = true) {x : Word}
    (hx : (x - a.W ρ).toNat < w) : (zoneRegion (ρ.w 2) z).mem x := by
  unfold inZone at h
  split at h
  · rename_i k hk
    have hk' := LinW.const?_eval ρ hk
    simp only [LinW.eval_sub, lin_eval, Tm.W_var] at hk'
    simp only [decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    unfold zoneRegion Machine.Region.mem
    simp only
    have hd : (-k).toNat < 2 ^ 64 := (-k).isLt
    have ea : a.W ρ = ρ.w 2 - BitVec.ofNat 64 (-k).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [ea] at hx
    generalize (-k).toNat = d at *
    have hz : (BitVec.ofNat 64 z).toNat = z := by simp; omega
    have hdd : (BitVec.ofNat 64 d).toNat = d := by simp; omega
    bv_omega
  · cases h

theorem memEq_sound (ρ : Env) {eq : Tm → Tm → Bool} (heq : ∀ a b, eq a b = true → a.W ρ = b.W ρ)
    {z : Option Nat} {ML MR : Tm} (h : memEq eq z ML MR = true) (x : Word)
    (hx : ∀ Z, z = some Z → ¬ (zoneRegion (ρ.w 2) Z).mem x) : ML.M ρ x = MR.M ρ x := by
  unfold memEq at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with e | ⟨hb, hall⟩
  · rw [e]
  · by_cases hin : ∃ p ∈ stores ML ++ stores MR, (x - p.1.W ρ).toNat < p.2
    · obtain ⟨p, hp, hlt⟩ := hin
      have := hall p hp
      simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
      rcases this with hz | hbytes
      · cases hzz : z with
        | none => simp [hzz] at hz
        | some Z => simp only [hzz] at hz; exact absurd (inZone_sound ρ hz hlt) (hx Z hzz)
      · have e := hbytes _ hlt
        have e2 := heq _ _ e
        rw [byteAt_W, byteAt_W, add_ofNat_sub] at e2
        exact eq_of_read8 e2
    · have hn : ∀ p ∈ stores ML ++ stores MR, p.2 ≤ (x - p.1.W ρ).toNat := fun p hp =>
        Nat.le_of_not_lt fun hl => hin ⟨p, hp, hl⟩
      rw [M_of_not_stores ρ x ML (fun p hp => hn p (List.mem_append_left _ hp)),
        M_of_not_stores ρ x MR (fun p hp => hn p (List.mem_append_right _ hp)), hb]

/-! ## Substitution and segment starts -/

/-- Interpret the cut's pinned words and selected memories in the
previous segment's valuation. -/
def Env.cutUsing (ρ : Env) (θ μ : Nat → Option Tm) : Env :=
  { ρ with
    w := fun i => match θ i with | some t => t.W ρ | none => ρ.w i
    m := fun j => match μ j with | some t => t.M ρ | none => ρ.m j }

def Env.cut (ρ : Env) (θ : Nat → Option Tm) (mv : Nat) (Mt : Tm) : Env :=
  ρ.cutUsing θ (fun j => if j = mv then some Mt else none)

@[simp] theorem Env.cut_u (ρ : Env) (θ : Nat → Option Tm) (mv : Nat) (Mt : Tm) :
    (ρ.cut θ mv Mt).u = ρ.u := rfl

theorem substUsing_eval (ρ : Env) {θ μ : Nat → Option Tm}
    (hθ : ∀ i t, θ i = some t → t.isW = true)
    (hμ : ∀ i t, μ i = some t → t.isM = true) :
    ∀ e, (substUsing θ μ e).eval ρ = e.eval (ρ.cutUsing θ μ) := by
  intro e
  induction e with
  | var i =>
    simp only [substUsing, Tm.eval, Env.cutUsing]
    cases hi : θ i with
    | none => rfl
    | some t => simp only [Option.getD_some]; exact Tm.eval_of_isW (hθ i t hi) ρ
  | mvar i =>
    cases hi : μ i with
    | none => simp [substUsing, Tm.eval, Env.cutUsing, hi]
    | some t =>
      simp only [substUsing, hi, Option.getD_some]
      exact Tm.eval_of_isM (hμ i t hi) ρ |>.trans (by simp [Tm.eval, Env.cutUsing, hi])
  | hv => rfl
  | lit => rfl
  | blit => rfl
  | _ => simp_all [substUsing, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M] <;> rfl

theorem cutMemories_isM {C : Cut} {σL σR : Side}
    (base : (C.base σL σR).isM = true) (right : (C.memRight.isNone || (C.memRight != some C.mem && σR.mem.isM)) = true) :
    ∀ j t, C.memories σL σR j = some t → t.isM = true := by
  intro j t h
  unfold Cut.memories at h
  split at h
  · rename_i found
    split at h
    · cases h
    · cases h
      have eq := beq_iff_eq.mp found
      simp [eq] at right
      exact right.2
  · split at h
    · split at h
      · cases h
      · cases h
        exact base
    · cases h

theorem noHv_eval {ρ : Env} (h' : Bool → Nat → Word) :
    ∀ e, noHv e = true → e.eval { ρ with h := h' } = e.eval ρ := by
  intro e he
  induction e with
  | hv => simp [noHv] at he
  | var | lit | blit | mvar => rfl
  | _ => simp_all [noHv, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

theorem uni_eval {side : Bool} {ρ ρ' : Env} (hw : ∀ i, i < 32 → ρ.w i = ρ'.w i)
    (hh : ∀ r, ρ.h side r = ρ'.h side r) : ∀ f, uniOk side f = true → f.eval ρ = f.eval ρ' := by
  intro f hf
  induction f with
  | var i => simp only [uniOk, decide_eq_true_eq] at hf; simp [Tm.eval, hw i hf]
  | hv b r => simp only [uniOk, beq_iff_eq] at hf; subst hf; simp [Tm.eval, hh r]
  | mvar => simp [uniOk] at hf
  | lit | blit => rfl
  | _ => simp_all [uniOk, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

/-- Storing the bytes read from `t` puts `t`'s bytes back. -/
theorem writeLE_readLE (m t : Word → Byte) :
    ∀ (n : Nat) (a x : Word), n < 2 ^ 64 → (x - a).toNat < n → writeLE m a (readLE t a n) n x = t x
  | 0, _, _, _, h => by simp at h
  | n + 1, a, x, hn, h => by
    simp only [writeLE]
    by_cases e : x = a
    · subst e
      simp only [if_true, readLE]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      have := (t x).isLt
      have : ((t x).toNat + 256 * readLE t (x + 1) n) % 2 ^ 8 = (t x).toNat := by omega
      exact this
    · simp only [e, if_false]
      have hd : readLE t a (n + 1) / 256 = readLE t (a + 1) n := by
        show ((t a).toNat + 256 * readLE t (a + 1) n) / 256 = _; have := (t a).isLt
        have : (t a).toNat < 256 := this
        omega
      rw [hd]
      exact writeLE_readLE m t n (a + 1) x (by omega) (by
        have : (x - a).toNat ≠ 0 := fun h0 => e (by bv_omega)
        rw [sub_succ_toNat x a e]; omega)

theorem zoneMemN_M {z : Nat} {base : Tm} {ρ : Env} {tm : Word → Byte} (hz : z < 2 ^ 64)
    (hw : ∀ i, ρ.w (zoneVar + i) =
      BitVec.ofNat 64 (readLE tm (ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * i)) 8)) :
    ∀ n, 8 * n ≤ z → ∀ x, (zoneMemN z base n).M ρ x =
      if (x - (ρ.w 2 - BitVec.ofNat 64 z)).toNat < 8 * n then tm x else base.M ρ x
  | 0, _, x => by simp [zoneMemN]
  | n + 1, hn, x => by
    have ih := zoneMemN_M (base := base) hz hw n (by omega) x
    have ha : (zoneAddr z n).W ρ = ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * n) := by
      unfold zoneAddr; rw [Tm.W, nf_eval]; simp only [Tm.eval_W, Tm.W_rop, evalR, Tm.W_var, Tm.W_lit]
      bv_omega
    have hv : ((Tm.var (zoneVar + n)).W ρ).toNat =
        readLE tm (ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * n)) 8 := by
      rw [Tm.W_var, hw, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Machine.readLE_lt _ _ 8)
    simp only [zoneMemN, Tm.M_st, ha, hv]
    generalize hlo : ρ.w 2 - BitVec.ofNat 64 z = lo at *
    by_cases hx : (x - (lo + BitVec.ofNat 64 (8 * n))).toNat < 8
    · rw [writeLE_readLE _ _ 8 _ _ (by omega) hx]
      have : (x - lo).toNat < 8 * (n + 1) := by bv_omega
      rw [if_pos this]
    · rw [writeLE_other _ _ _ _ _ (by omega), ih]
      have e : (x - lo).toNat < 8 * (n + 1) ↔ (x - lo).toNat < 8 * n := by bv_omega
      simp only [e]

/-- Reconstruct the right memory from its zone words and the common bytes outside the zone. -/
theorem zoneMem_eq {z : Nat} {base : Tm} {ρ : Env} {rightMem : Mem}
    (hz : z < 2 ^ 64) (h8 : z % 8 = 0)
    (hw : ∀ i, ρ.w (zoneVar + i) =
      BitVec.ofNat 64 (readLE rightMem (ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * i)) 8))
    (outside : ∀ x, ¬ (x - (ρ.w 2 - BitVec.ofNat 64 z)).toNat < z → rightMem x = base.M ρ x) :
    (zoneMem z base).M ρ = rightMem := by
  funext x
  unfold zoneMem
  rw [zoneMemN_M hz hw (z / 8) (by omega) x]
  split
  · rfl
  · rename_i hx
    exact (outside x (by omega)).symm

theorem factsPath_holds {ρ : Env} {fs : List Tm} (h : ∀ f ∈ fs, f.B ρ = true) :
    (factsPath fs).Holds ρ := by
  intro q hq
  simp only [factsPath, List.mem_map] at hq
  obtain ⟨f, hf, rfl⟩ := hq
  have := h f hf
  rw [← norm_B, litOf_B] at this
  simpa using this

theorem disjA (a b : Word) (w ow i : Nat) (hi : i < ow)
    (h1 : ¬ (b + BitVec.ofNat 64 w).ult b) (h2 : ¬ a.ult (b + BitVec.ofNat 64 w))
    (h3 : ¬ (a + BitVec.ofNat 64 (ow - 1)).ult a) (hw : w < 2 ^ 64) (how : ow < 2 ^ 64) :
    w ≤ (a + BitVec.ofNat 64 i - b).toNat := by
  simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt] at h1 h2 h3
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub] at *
  have := a.isLt; have := b.isLt
  omega

theorem disjB (a b : Word) (w ow i : Nat) (hi : i < ow)
    (h1 : ¬ (a + BitVec.ofNat 64 ow).ult a) (h2 : ¬ b.ult (a + BitVec.ofNat 64 ow))
    (h3 : ¬ (b + BitVec.ofNat 64 (w - 1)).ult b) (hw : w < 2 ^ 64) (how : ow < 2 ^ 64) :
    w ≤ (a + BitVec.ofNat 64 i - b).toNat := by
  simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt] at h1 h2 h3
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub] at *
  have := a.isLt; have := b.isLt
  omega

theorem orT_B (ρ : Env) (x y : Tm) : (orT x y).B ρ = (x.B ρ || y.B ρ) := by
  unfold orT Tm.B; simp only [Tm.eval]; split
  · rename_i h; rw [h]; rfl
  · rename_i h; simp only [Bool.not_eq_true] at h; rw [h]; rfl

theorem andT_B (ρ : Env) : ∀ xs : List Tm, (andT xs).B ρ = true → ∀ x ∈ xs, x.B ρ = true
  | [], _ => by simp
  | [x], h => by simpa [andT] using h
  | x :: y :: ys, h => by
    simp only [andT, Tm.B_bnot, orT_B, Bool.not_or, Bool.not_not, Bool.and_eq_true] at h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1
    · exact andT_B ρ (y :: ys) h.2 z hz

theorem pushLit_holds {ρ : Env} {P : Path} (hP : P.Holds ρ) {t : Tm} {b : Bool}
    (ht : t.B ρ = b) : (pushLit t b P).Holds ρ := by
  intro q hq
  simp only [pushLit, List.mem_cons] at hq
  rcases hq with rfl | hq
  · have hl := litOf_B ρ (norm t)
    rw [norm_B, ht] at hl
    simp only
    revert hl; cases b <;> cases (litOf (norm t)).1.B ρ <;> cases (litOf (norm t)).2 <;> simp
  · exact hP q hq

theorem provesCases_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {ρ : Env} :
    ∀ n P cs, provesCases dec n P cs = true → P.Holds ρ → ∃ conj ∈ cs, ∀ l ∈ conj, l.B ρ = true := by
  have direct0 : ∀ (P : Path) (cs : List (List Tm)), P.Holds ρ →
      (cs.any fun conj => conj.all fun l => dec P (norm l) == some true) = true →
      ∃ conj ∈ cs, ∀ l ∈ conj, l.B ρ = true := by
    intro P cs hP h
    obtain ⟨conj, hc, hall⟩ := List.any_eq_true.1 h
    refine ⟨conj, hc, fun l hl => ?_⟩
    have := hdec ρ P _ true (by simpa using List.all_eq_true.1 hall l hl) hP
    rwa [norm_B] at this
  have direct : ∀ (P : Path) (cs : List (List Tm)), P.Holds ρ → provesConj dec P cs = true →
      ∃ conj ∈ cs, ∀ l ∈ conj, l.B ρ = true := by
    intro P cs hP h
    unfold provesConj at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact direct0 _ cs (fun q hq => hP q (List.mem_filter.1 hq).1) h
    · exact direct0 P cs hP (Bool.and_eq_true_iff.1 h).2
  intro n
  induction n with
  | zero => intro P cs h hP; exact direct P cs hP h
  | succ n ih =>
    intro P cs h hP
    simp only [provesCases, Bool.or_eq_true] at h
    rcases h with h | h
    · exact direct P cs hP h
    · split at h
      · rename_i c x y b hf
        simp only [Bool.and_eq_true] at h
        have hq := List.mem_of_find?_eq_some hf
        have hv := hP _ hq
        have hP' : Path.Holds ρ (P.erase (.ite c x y, b)) :=
          fun q hq' => hP q (List.mem_of_mem_erase hq')
        have hite : (Tm.ite c x y).B ρ = if c.B ρ then x.B ρ else y.B ρ := by
          unfold Tm.B; simp only [Tm.eval]; cases (Tm.eval ρ c).B <;> rfl
        simp only at hv
        rw [hite] at hv
        cases hc : c.B ρ
        · rw [hc] at hv; simp only [Bool.false_eq_true, if_false] at hv
          exact ih _ _ h.2 (pushLit_holds (pushLit_holds hP' hv) hc)
        · rw [hc] at hv; simp only [if_true] at hv
          exact ih _ _ h.1 (pushLit_holds (pushLit_holds hP' hv) hc)
      · cases h

theorem disjP_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) {a b : Tm} {ow w : Nat} (h : disjP dec P a ow b w = true) :
    ∀ i < ow, w ≤ (a.W ρ + BitVec.ofNat 64 i - b.W ρ).toNat := by
  unfold disjP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, how⟩, hd⟩ := h
  have hconj : ∃ conj ∈ disjLits a b ow w, ∀ l ∈ conj, l.B ρ = true := by
    rcases Bool.or_eq_true_iff.1 hd with hd | hd
    · exact provesCases_sound hdec _ _ _ hd hP
    · have hb := hdec ρ P _ true (by simpa using hd) hP
      rw [norm_B] at hb
      simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit, Bool.or_false,
        Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · exact ⟨_, by simp [disjLits], andT_B ρ _ hb⟩
      · exact ⟨_, by simp [disjLits], andT_B ρ _ hb⟩
  obtain ⟨conj, hc, hs⟩ := hconj
  intro i hi
  simp only [disjLits, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · have h1 := hs _ (List.mem_cons_self ..)
    have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [Tm.B_bnot, Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true'] at h1 h2 h3
    exact disjA _ _ _ _ _ hi (by rw [h1]; simp) (by rw [h2]; simp) (by rw [h3]; simp) hw how
  · have h1 := hs _ (List.mem_cons_self ..)
    have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [Tm.B_bnot, Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true'] at h1 h2 h3
    exact disjB _ _ _ _ _ hi (by rw [h1]; simp) (by rw [h2]; simp) (by rw [h3]; simp) hw how

theorem ule_B (ρ : Env) (a b : Tm) : (Tm.bnot (.br .bltu b a)).B ρ = true ↔ a.W ρ ≤ b.W ρ := by
  simp only [Tm.B, Tm.eval, V.B_b, Tm.eval_W, evalBr, BitVec.ult, Bool.not_eq_true',
    BitVec.le_def]
  by_cases h : (Tm.W ρ b).toNat < (Tm.W ρ a).toNat <;> simp [h] <;> omega

theorem sepT_sound (ρ : Env) (a : Tm) (w : Nat) (b : Tm) (l : Nat) (h : (sepT a w b l).B ρ = true) :
    a.W ρ ≤ a.W ρ + BitVec.ofNat 64 w ∧ b.W ρ ≤ b.W ρ + BitVec.ofNat 64 l ∧
      (a.W ρ + BitVec.ofNat 64 w ≤ b.W ρ ∨ b.W ρ + BitVec.ofNat 64 l ≤ a.W ρ) := by
  have h1 := ule_B ρ a (Tm.rop .add a (.lit (BitVec.ofNat 64 w)))
  have h2 := ule_B ρ b (Tm.rop .add b (.lit (BitVec.ofNat 64 l)))
  have h3 := ule_B ρ (Tm.rop .add a (.lit (BitVec.ofNat 64 w))) b
  have h4 := ule_B ρ (Tm.rop .add b (.lit (BitVec.ofNat 64 l))) a
  simp only [Tm.W_rop, Tm.W_lit, evalR] at h1 h2 h3 h4
  have hb : ∀ x : Bool, (Tm.blit x).B ρ = x := fun _ => rfl
  have hi : ∀ c x y : Tm, (Tm.ite c x y).B ρ = if c.B ρ then x.B ρ else y.B ρ := by
    intro c x y; simp only [Tm.B, Tm.eval]; split <;> simp_all
  simp only [sepT, hi, hb] at h
  revert h
  cases e1 : (Tm.bnot (.br .bltu (Tm.rop .add a (.lit (BitVec.ofNat 64 w))) a)).B ρ <;>
    cases e2 : (Tm.bnot (.br .bltu (Tm.rop .add b (.lit (BitVec.ofNat 64 l))) b)).B ρ <;>
    cases e3 : (Tm.bnot (.br .bltu b (Tm.rop .add a (.lit (BitVec.ofNat 64 w))))).B ρ <;>
    cases e4 : (Tm.bnot (.br .bltu a (Tm.rop .add b (.lit (BitVec.ofNat 64 l))))).B ρ <;>
    simp_all

/-- Two regions of a separation fact: a byte range in one misses every byte range in the other. -/
theorem sep_apart (A S X B J K : Word) (W F n w : Nat) (hW : W < 2 ^ 64) (hF : F < 2 ^ 64)
    (h1 : A ≤ A + BitVec.ofNat 64 W) (h2 : S ≤ S + BitVec.ofNat 64 F)
    (h3 : A + BitVec.ofNat 64 W ≤ S ∨ S + BitVec.ofNat 64 F ≤ A)
    (hc : (X = A + J ∧ J.toNat + n ≤ W ∧ B = S + K ∧ K.toNat + w ≤ F) ∨
      (X = S + K ∧ K.toNat + n ≤ F ∧ B = A + J ∧ J.toNat + w ≤ W)) :
    ∀ i < n, w ≤ (X + BitVec.ofNat 64 i - B).toNat := by
  intro i hi
  simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 h3
  rw [Nat.mod_eq_of_lt hW] at h1 h3
  rw [Nat.mod_eq_of_lt hF] at h2 h3
  have hA := A.isLt; have hS := S.isLt; have hJ := J.isLt; have hK := K.isLt
  rcases hc with ⟨rfl, hj, rfl, hk⟩ | ⟨rfl, hk, rfl, hj⟩ <;>
  · rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases h3 with h3 | h3 <;> omega

theorem sepRegion_sound (ρ : Env) {x a : Tm} {n W : Nat} (h : sepRegion x n a W = true) :
    ∃ J : Word, x.W ρ = a.W ρ + J ∧ J.toNat + n ≤ W := by
  unfold sepRegion at h
  split at h
  · rename_i j hj
    refine ⟨j, ?_, by simpa using h⟩
    have := LinW.const?_eval ρ hj
    simp [lin_eval] at this
    rw [BitVec.sub_eq_iff_eq_add] at this; rw [BitVec.add_comm] at this; exact this
  · cases h

theorem sepCovers_sound {P : Path} {ρ : Env} (hP : P.Holds ρ) {x b : Tm} {n w : Nat}
    (h : sepCovers P x n b w = true) : ∀ i < n, w ≤ (x.W ρ + BitVec.ofNat 64 i - b.W ρ).toNat := by
  unfold sepCovers at h
  obtain ⟨q, hq, hh⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at hh
  obtain ⟨hq2, hh⟩ := hh
  split at hh
  case h_2 => cases hh
  rename_i a W s F _
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨heq, hW⟩, hF⟩, hr⟩ := hh
  have hB : (sepT a W s F).B ρ = true := by rw [← heq, hP q hq, hq2]
  obtain ⟨h1, h2, h3⟩ := sepT_sound ρ a W s F hB
  rcases hr with ⟨hx, hb⟩ | ⟨hx, hb⟩
  · obtain ⟨J, hJ, hJn⟩ := sepRegion_sound ρ hx
    obtain ⟨K, hK, hKw⟩ := sepRegion_sound ρ hb
    exact sep_apart _ _ _ _ J K W F n w hW hF h1 h2 h3 (.inl ⟨hJ, hJn, hK, hKw⟩)
  · obtain ⟨K, hK, hKn⟩ := sepRegion_sound ρ hx
    obtain ⟨J, hJ, hJw⟩ := sepRegion_sound ρ hb
    exact sep_apart _ _ _ _ J K W F n w hW hF h1 h2 h3 (.inr ⟨hK, hKn, hJ, hJw⟩)


theorem resolveP_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (op : LdOp) : ∀ m a, (resolveP dec P op m a).eval ρ = (Tm.ld op m a).eval ρ
  | .st w m b v, a => by
    unfold resolveP
    split
    · rename_i k hk
      split
      · rename_i h
        have hab : a.W ρ = b.W ρ + BitVec.ofNat 64 k.toNat := by
          have := LinW.const?_eval ρ hk; simp [lin_eval] at this; rw [BitVec.ofNat_toNat]; simp; bv_omega
        rw [resolveP_eval hdec hP op m a]
        simp only [Tm.eval, Tm.eval_M, Tm.eval_W, Tm.M_st]
        congr 1; apply loadVal_congr; refine (readLE_writeLE_out _ _ _ _ ?_).symm
        intro i hi; rw [hab]
        have : b.W ρ + BitVec.ofNat 64 k.toNat + BitVec.ofNat 64 i - b.W ρ =
          BitVec.ofNat 64 (k.toNat + i) := by apply BitVec.eq_of_toNat_eq; simp; omega
        rw [this]; simp; omega
      · exact nf_eval ..
    · split
      · rename_i _ hd
        rw [resolveP_eval hdec hP op m a]
        simp only [Tm.eval, Tm.eval_M, Tm.eval_W, Tm.M_st]
        congr 1; apply loadVal_congr; refine (readLE_writeLE_out _ _ _ _ ?_).symm
        rcases Bool.or_eq_true _ _ ▸ hd with hs | hd
        · exact sepCovers_sound hP hs
        · exact disjP_sound hdec hP hd
      · split
        · rename_i equal
          have addr := hdec ρ P _ true (beq_iff_eq.1 equal) hP
          rw [norm_B] at addr
          simp only [Tm.B_br, evalBr, beq_iff_eq] at addr
          rw [nf_eval]
          simp only [Tm.eval, Tm.eval_W, addr]
        · exact nf_eval ..
  | .var _, _ | .hv .., _ | .lit _, _ | .rop .., _ | .rwop .., _ | .uop .., _ | .sh .., _
  | .shw .., _ | .ld .., _ | .b2w _, _ | .blit _, _ | .br .., _ | .bnot _, _ | .mvar _, _
  | .ite .., _ | .uf .., _ => by
    unfold resolveP
    cases ht : tableLd dec P op _ _ with
    | none => rw [Option.getD_none]; exact nf_eval ..
    | some t => rw [Option.getD_some]; exact tableLd_eval hdec hP ht

theorem and_keep (x c : Word) (h : x &&& ~~~c = 0) : x &&& c = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at this ⊢
  cases hx : x.getLsbD i <;> cases hc : c.getLsbD i <;> simp_all

theorem hiB_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

theorem hiB_lt (ρ : Env) (t : Tm) : (t.W ρ).toNat < 2 ^ hiB t := by
  fun_induction hiB t with
  | case1 c => simpa using Nat.lt_log2_self
  | case2 a b iha ihb =>
    simp only [Tm.W_rop, evalR, BitVec.toNat_and]
    rcases Nat.le_total (hiB a) (hiB b) with h | h
    · rw [Nat.min_eq_left h]; exact Nat.lt_of_le_of_lt Nat.and_le_left iha
    · rw [Nat.min_eq_right h]; exact Nat.lt_of_le_of_lt Nat.and_le_right ihb
  | case3 a b iha ihb =>
    simp only [Tm.W_rop, evalR, BitVec.toNat_or]
    exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le iha (hiB_pow_mono (Nat.le_max_left ..)))
      (Nat.lt_of_lt_of_le ihb (hiB_pow_mono (Nat.le_max_right ..)))
  | case4 a b iha ihb =>
    simp only [Tm.W_rop, evalR, BitVec.toNat_add]
    have h1 := Nat.lt_of_lt_of_le iha (hiB_pow_mono (Nat.le_max_left (hiB a) (hiB b)))
    have h2 := Nat.lt_of_lt_of_le ihb (hiB_pow_mono (Nat.le_max_right (hiB a) (hiB b)))
    rw [Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  | case5 c a iha =>
    simp only [Tm.W_rop, Tm.W_lit, evalR, BitVec.toNat_mul]
    refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    rw [Nat.pow_add]
    split
    · rename_i hp
      have e : (BitVec.toNat c) * (Tm.W ρ a).toNat = 2 ^ (BitVec.toNat c).log2 * (Tm.W ρ a).toNat :=
        congrArg (· * (Tm.W ρ a).toNat) hp
      rw [e]
      exact Nat.mul_lt_mul_of_pos_left iha (Nat.two_pow_pos _)
    · exact Nat.mul_lt_mul'' Nat.lt_log2_self iha
  | case6 a b _ iha ihb =>
    simp only [Tm.W_rop, evalR, BitVec.toNat_mul]
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mul_lt_mul'' iha ihb)
  | case7 a k iha =>
    simp only [Tm.W_sh, evalSh, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le iha (hiB_pow_mono (by omega))
  | case8 a k iha =>
    simp only [Tm.W_sh, evalSh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mul_lt_mul_of_pos_right iha (Nat.two_pow_pos _))
  | case9 m a =>
    simp only [Tm.W_ld, loadVal, read8, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by simpa using Machine.readLE_lt (m.M ρ) (a.W ρ) 1)
  | case10 m a =>
    simp only [Tm.W_ld, loadVal, read16, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by simpa using Machine.readLE_lt (m.M ρ) (a.W ρ) 2)
  | case11 m a =>
    simp only [Tm.W_ld, loadVal, read32, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by simpa using Machine.readLE_lt (m.M ρ) (a.W ρ) 4)
  | case12 t => exact Nat.lt_of_lt_of_le (BitVec.isLt _) (hiB_pow_mono (by simp_all))

theorem keepsB_sound (ρ : Env) {a : Tm} {c : Word} (h : keepsB a c = true) :
    a.W ρ &&& ~~~c = 0 := by
  simp only [keepsB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hn, hm⟩ := h
  have hlt := hiB_lt ρ a
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmi := congrArg (fun v => v.getLsbD i) hm
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and] at hmi ⊢
  cases hx : (a.W ρ).getLsbD i
  · simp
  · have : i < hiB a := by
      rcases Nat.lt_or_ge i (hiB a) with hc | hc
      · exact hc
      · have h2 : (a.W ρ).toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (hiB_pow_mono hc))
        simp [BitVec.getLsbD, h2] at hx
    have ht : (2 ^ hiB a - 1).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_one]; simp [this]
    simp only [ht, Bool.true_and] at hmi
    simp [hmi]

theorem loB_bit (ρ : Env) (t : Tm) : ∀ i < loB t, (t.W ρ).getLsbD i = false := by
  fun_induction loB t with
  | case1 c a hp =>
    intro i hi
    have hl : c.toNat.log2 < 64 := by
      have := c.isLt; rw [hp] at this
      exact (Nat.pow_lt_pow_iff_right (by omega)).1 this
    have hc : c = BitVec.twoPow 64 c.toNat.log2 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (by
        rw [← hp]; exact c.isLt)]; exact hp
    simp only [Tm.W_rop, Tm.W_lit, evalR]
    rw [hc, BitVec.mul_comm, ← BitVec.shiftLeft_eq_mul_twoPow, BitVec.getLsbD_shiftLeft]
    simp [hi]
  | case2 => intro i hi; omega
  | case3 a k =>
    intro i hi
    simp only [Tm.W_sh, evalSh, BitVec.getLsbD_shiftLeft]
    simp [hi]
  | case4 a b iha ihb =>
    intro i hi
    simp only [Tm.W_rop, evalR, BitVec.getLsbD_and]
    rcases (show i < loB a ∨ i < loB b by omega) with h | h
    · simp [iha i h]
    · simp [ihb i h]
  | case5 a b iha ihb =>
    intro i hi
    simp only [Tm.W_rop, evalR, BitVec.getLsbD_or]
    rw [iha i (by omega), ihb i (by omega)]; rfl
  | case6 => intro i hi; simp_all

theorem or_and_high (x y c : Word) (n : Nat) (hy : ∀ i < n, y.getLsbD i = false)
    (hc : c.toNat < 2 ^ n) : (x ||| y) &&& c = x &&& c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  rcases Nat.lt_or_ge i n with h | h
  · rw [hy i h]; simp
  · have : c.getLsbD i = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) h))
    simp [this]

theorem dropHigh_and (ρ : Env) (c : Word) (t : Tm) :
    (dropHigh c t).W ρ &&& c = t.W ρ &&& c := by
  fun_induction dropHigh c t with
  | case1 x y h ih =>
    rw [ih, Tm.W_rop, evalR, or_and_high _ _ _ _ (loB_bit ρ y) h]
  | case2 x y _ h ih =>
    rw [ih, Tm.W_rop, evalR, BitVec.or_comm, or_and_high _ _ _ _ (loB_bit ρ x) h]
  | case3 => rfl
  | case4 => rfl

theorem andLit_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (a : Tm) (c : Word) (swap : Bool) :
    (andLit dec P a c swap).eval ρ = .w (a.W ρ &&& c) := by
  unfold andLit
  rw [← dropHigh_and ρ c a]
  generalize dropHigh c a = a
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨hw, hk | hd⟩
    · rw [Tm.eval_of_isW hw, and_keep _ _ (keepsB_sound ρ hk)]
    · have hb := hdec ρ P _ true hd hP
      rw [norm_B] at hb
      simp only [Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, beq_iff_eq] at hb
      rw [Tm.eval_of_isW hw, and_keep _ _ hb]
  · split
    · simp [Tm.eval, evalR, BitVec.and_comm]
    · simp [Tm.eval, evalR]

theorem andP_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (a b : Tm) : (andP dec P a b).eval ρ = .w (a.W ρ &&& b.W ρ) := by
  unfold andP
  split
  · rw [andLit_eval hdec hP, Tm.W_lit]
  · split
    · rw [andLit_eval hdec hP, Tm.W_lit, BitVec.and_comm]
    · simp [Tm.eval, evalR]

theorem simpP_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (t : Tm) : (simpP dec P t).eval ρ = t.eval ρ := by
  induction t with
  | b2w c ic =>
    simp only [simpP]
    split
    · rename_i b h
      have := hdec ρ P _ b h hP
      rw [norm_B, Tm.B, ic, ← Tm.B] at this
      simp [Tm.eval, this]
    · simp only [Tm.eval, Tm.eval_B]; rw [Tm.B, ic]; rfl
  | ld op m a im ia =>
    simp only [simpP]; rw [resolveP_eval hdec hP]
    simp only [Tm.eval, Tm.eval_M, Tm.eval_W]; rw [Tm.M, im, Tm.W, ia]; rfl
  | rop op a b ia ib =>
    cases op with
    | and =>
      simp only [simpP]; rw [andP_eval hdec hP]
      simp only [Tm.eval, evalR, Tm.eval_W]; rw [Tm.W, ia, Tm.W, ib]; rfl
    | _ => simp only [simpP, Tm.eval, Tm.eval_W]; rw [Tm.W, ia, Tm.W, ib]; rfl
  | ite c a b ic ia ib =>
    simp only [simpP]
    split
    · rename_i h
      have := hdec ρ P _ true h hP
      rw [norm_B, Tm.B, ic, ← Tm.B] at this
      rw [ia]; simp [Tm.eval, this]
    · rename_i h
      have := hdec ρ P _ false h hP
      rw [norm_B, Tm.B, ic, ← Tm.B] at this
      rw [ib]; simp [Tm.eval, this]
    · simp only [Tm.eval, ic, ia, ib]
  | _ => simp_all [simpP, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

theorem simpP_W {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (t : Tm) : (simpP dec P t).W ρ = t.W ρ := by
  rw [Tm.W, simpP_eval hdec hP]; rfl

section
open NoCompiler.Machine.Bytes

theorem ffff_bit {i : Nat} (hi : i < 32) : (4294967295 : Word).getLsbD i = true := by
  have : (4294967295 : Word).toNat = 2 ^ 32 - 1 := rfl
  simp only [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hi

theorem lo32_bit (ρ : Env) (t : Tm) : ∀ (s : Nat) (m p : Tm), lo32 t = some (s, m, p) →
    ∀ i < 32, (t.W ρ).getLsbD i =
      (decide (s ≤ i) && (loadVal .lwu (m.M ρ) (p.W ρ)).getLsbD (i - s)) := by
  induction t using lo32.induct with
  | case1 m p =>
    intro s m' p' h i hi
    simp only [lo32] at h
    cases h
    show (loadVal .lwu (m.M ρ) (p.W ρ)).getLsbD i = _
    rw [Nat.sub_zero, decide_eq_true (Nat.zero_le i), Bool.true_and]
  | case2 c t hp ih =>
    intro s m p h i hi
    simp only [lo32] at h
    rw [if_pos hp, Option.map_eq_some_iff] at h
    obtain ⟨⟨s0, m0, p0⟩, h0, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hl : c.toNat.log2 < 64 := by
      have := c.isLt; rw [hp] at this
      exact (Nat.pow_lt_pow_iff_right (by omega)).1 this
    have hc : c = BitVec.twoPow 64 c.toNat.log2 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (by
        rw [← hp]; exact c.isLt)]; exact hp
    generalize c.toNat.log2 = k at hl hc ⊢
    subst hc
    simp only [Tm.W_rop, Tm.W_lit, evalR]
    rw [BitVec.mul_comm, ← BitVec.shiftLeft_eq_mul_twoPow, BitVec.getLsbD_shiftLeft]
    by_cases hk : i < k
    · have : ¬ (s0 + k ≤ i) := by omega
      simp [hk, this]
    · rw [ih s0 m0 p0 h0 (i - k) (by omega)]
      have e : i - k - s0 = i - (s0 + k) := by omega
      have h64 : i < 64 := by omega
      have hd : decide (s0 ≤ i - k) = decide (s0 + k ≤ i) := decide_eq_decide.2 (by omega)
      simp [hk, h64, e, hd]
  | case4 t ih =>
    intro s m p h i hi
    simp only [lo32, ite_true] at h
    simp only [Tm.W_rop, Tm.W_lit, evalR, BitVec.getLsbD_and, ffff_bit hi, Bool.true_and]
    exact ih s m p h i hi
  | case6 t _ ih =>
    intro s m p h i hi
    simp only [lo32, ite_true] at h
    simp only [Tm.W_rop, Tm.W_lit, evalR, BitVec.getLsbD_and, ffff_bit hi, Bool.and_true]
    exact ih s m p h i hi
  | case8 x y hy ih =>
    intro s m p h i hi
    simp only [lo32, hy, ite_true] at h
    simp only [Tm.W_rop, evalR, BitVec.getLsbD_or, loB_bit ρ y i (by omega), Bool.or_false]
    exact ih s m p h i hi
  | case9 x y hy hx ih =>
    intro s m p h i hi
    simp only [lo32, hy, hx, ite_true, ite_false] at h
    simp only [Tm.W_rop, evalR, BitVec.getLsbD_or, loB_bit ρ x i (by omega), Bool.false_or]
    exact ih s m p h i hi
  | case11 t ih =>
    intro s m p h i hi
    simp only [lo32, ite_true] at h
    rw [← ih s m p h i hi]
    simp only [Tm.W_rwop, Tm.W_lit, evalRW, w32, BitVec.add_zero, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_setWidth]
    simp [hi, show i < 64 by omega]
  | case13 x c y k hc ih =>
    intro s m p h i hi
    simp only [lo32, hc, ite_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, hx⟩ := hc
    have hxb : (x.W ρ).getLsbD (32 + i) = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hiB_lt ρ x)
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) hx) (Nat.pow_le_pow_right (by decide) (by omega))))
    have hc : (4294967296 : Word) = BitVec.twoPow 64 32 := by decide
    simp only [Tm.W_sh, Tm.W_rop, Tm.W_lit, evalSh, evalR, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, Nat.add_comm 32 i ▸ hxb, Bool.false_or]
    rw [hc, BitVec.mul_comm, ← BitVec.shiftLeft_eq_mul_twoPow, BitVec.getLsbD_shiftLeft]
    rw [← ih s m p h i hi, hxb]
    simp [show 32 + i < 64 by omega]
  | case3 c t hp => intro s m p h; simp only [lo32] at h; rw [if_neg hp] at h; cases h
  | case5 c t hc => intro s m p h; simp only [lo32] at h; rw [if_neg hc] at h; cases h
  | case7 t c ht hc =>
    intro s m p h
    cases t with
    | lit c' => exact (ht c' rfl).elim
    | _ => simp only [lo32] at h; rw [if_neg hc] at h; cases h
  | case10 x y hy hx => intro s m p h; simp only [lo32] at h; rw [if_neg hy, if_neg hx] at h; cases h
  | case12 t c hc => intro s m p h; simp only [lo32] at h; rw [if_neg hc] at h; cases h
  | case14 x c y k hc => intro s m p h; simp only [lo32] at h; rw [if_neg hc] at h; cases h
  | case15 t h1 h2 h3 h4 h5 h6 h7 =>
    intro s m p h
    unfold lo32 at h
    split at h <;> first | exact (h1 _ _ rfl).elim | exact (h2 _ _ rfl).elim | exact (h3 _ _ rfl).elim | exact (h4 _ _ rfl).elim | exact (h5 _ _ rfl).elim | exact (h6 _ _ rfl).elim | exact (h7 _ _ _ _ rfl).elim | cases h

/-- `sext_lane` for the word itself shifted. -/
theorem sext_lane' (L : Word) (s : Nat) (hs : s = 0 ∨ s = 8 ∨ s = 16 ∨ s = 24) :
    (((L <<< s).setWidth 32 + (0 : Word).setWidth 32).signExtend 64).sshiftRight 24 =
      (byte L (3 - s / 8)).signExtend 64 := by
  have z : (L <<< s).setWidth 32 + (0 : Word).setWidth 32 = (L <<< s).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [z]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [byte, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]
  have hs' : s ≤ 24 ∧ s % 8 = 0 := by omega
  have e : 8 * (3 - s / 8) = 24 - s := by omega
  rw [e]
  rcases (show j < 8 ∨ (8 ≤ j ∧ j < 40) ∨ 40 ≤ j by omega) with h | h | h
  · have : 24 + j < 32 := by omega
    simp [h, this, hj, show ¬ 64 ≤ j by omega, show 24 + j < 64 by omega, show ¬ (24 + j < s) by omega]
    congr 1; omega
  · simp [show ¬ j < 8 by omega, hj, show ¬ 64 ≤ j by omega, show 24 + j < 64 by omega, show ¬ (24 + j < 32) by omega,
      show ¬ (31 < s) by omega]
    congr 1; omega
  · simp [show ¬ j < 8 by omega, hj, show ¬ 64 ≤ j by omega, show ¬ (24 + j < 64) by omega, show ¬ (31 < s) by omega]
    congr 1; omega

/-- A word's byte `3 - s/8`, sign-extended, from the word shifted up by `s` into 32 bits. -/
theorem sext_lane (x L : Word) (s : Nat) (hs : s = 0 ∨ s = 8 ∨ s = 16 ∨ s = 24)
    (hx : ∀ i < 32, x.getLsbD i = (decide (s ≤ i) && L.getLsbD (i - s))) :
    evalSh .srai (evalRW .addw x 0) 24 = (byte L (3 - s / 8)).signExtend 64 := by
  have e : x.setWidth 32 = (L <<< s).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h64 : i < 64 := by omega
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hx i hi]
    cases h : decide (s ≤ i) <;> simp_all
  simp only [evalSh, evalRW, w32, e]
  exact sext_lane' L s hs

/-- `lb` reads byte `k` of the word `lwu` reads. -/
theorem lb_byte (M : Mem) (P : Word) {k : Nat} (hk : k < 4) :
    loadVal .lb M (P + BitVec.ofNat 64 k) = (byte (loadVal .lwu M P) k).signExtend 64 := by
  simp only [loadVal, read32]
  rw [byte_ofNat_readLE M P (by decide) hk]
  congr 1
  have := (M (P + BitVec.ofNat 64 k)).isLt
  apply BitVec.eq_of_toNat_eq
  simp [readLE, Nat.mod_eq_of_lt this]

theorem eval_sh_congr {ρ : Env} {x y : Tm} (op : ShOp) (n : Nat) (h : x.eval ρ = y.eval ρ) :
    (Tm.sh op x n).eval ρ = (Tm.sh op y n).eval ρ := by
  show V.w (evalSh op (x.eval ρ).W n) = V.w (evalSh op (y.eval ρ).W n); rw [h]

theorem sextB_eval (ρ : Env) (t : Tm) : (sextB t).eval ρ = t.eval ρ := by
  induction t using sextB.induct with
  | case1 a a1 t s m p hlo hs ha ih =>
    have ha' : sextB a = Tm.rwop .addw t (.lit 0) := ha
    simp only [sextB, ha', if_true, hlo, hs]
    have hW : a.W ρ = evalRW .addw (t.W ρ) 0 := by
      rw [Tm.W, ← ih, ha']; rfl
    show Tm.eval ρ (.ld .lb m (.rop .add p (.lit (BitVec.ofNat 64 (3 - s / 8))))) =
      .w (evalSh .srai (a.W ρ) 24)
    rw [hW, sext_lane _ _ s hs (lo32_bit ρ t s m p hlo), ← lb_byte _ _ (by omega)]
    rfl
  | case2 a a1 t s m p hlo hs ha ih =>
    have ha' : sextB a = Tm.rwop .addw t (.lit 0) := ha
    simp only [sextB, ha', if_true, hlo, hs, if_false]
    rw [← ha']; exact eval_sh_congr _ _ ih
  | case3 a a1 t hlo ha ih =>
    have ha' : sextB a = Tm.rwop .addw t (.lit 0) := ha
    simp only [sextB, ha', if_true, hlo]
    rw [← ha']; exact eval_sh_congr _ _ ih
  | case4 a a1 t c ha hc ih =>
    have ha' : sextB a = Tm.rwop .addw t (.lit c) := ha
    simp only [sextB, ha', if_true, hc, if_false]
    rw [← ha']; exact eval_sh_congr _ _ ih
  | case5 a a1 hn ih =>
    have hn' : ∀ t c, sextB a = Tm.rwop .addw t (.lit c) → False := hn
    simp only [sextB, if_true]
    first
    | exact eval_sh_congr _ _ ih
    | (split
       · rename_i t c h; exact (hn' t c h).elim
       · exact eval_sh_congr _ _ ih)
  | case6 a n hn ih =>
    simp only [sextB, hn, if_false]
    exact eval_sh_congr _ _ ih
  | case7 op a b iha ihb =>
    simp only [sextB]
    show V.w (evalR op ((sextB a).eval ρ).W ((sextB b).eval ρ).W) = V.w (evalR op (a.eval ρ).W (b.eval ρ).W)
    rw [iha, ihb]
  | case8 op a b iha ihb =>
    simp only [sextB]
    show V.w (evalRW op ((sextB a).eval ρ).W ((sextB b).eval ρ).W) = V.w (evalRW op (a.eval ρ).W (b.eval ρ).W)
    rw [iha, ihb]
  | case9 op a iha =>
    simp only [sextB]
    show V.w (evalU op ((sextB a).eval ρ).W) = V.w (evalU op (a.eval ρ).W)
    rw [iha]
  | case10 op a n hop iha =>
    cases op <;> first | exact (hop rfl).elim | (simp only [sextB]; exact eval_sh_congr _ _ iha)
  | case11 op a n iha =>
    simp only [sextB]
    show V.w (evalShW op ((sextB a).eval ρ).W n) = V.w (evalShW op (a.eval ρ).W n)
    rw [iha]
  | case12 c a b iha ihb =>
    simp only [sextB]
    show (if (c.eval ρ).B then (sextB a).eval ρ else (sextB b).eval ρ) =
      (if (c.eval ρ).B then a.eval ρ else b.eval ρ)
    rw [iha, ihb]
  | case13 t h1 h2 h3 h4 h5 h6 h7 =>
    unfold sextB
    split <;> first | exact (h1 _ _ rfl).elim | exact (h2 _ _ _ rfl).elim | exact (h3 _ _ _ rfl).elim | exact (h4 _ _ rfl).elim | exact (h5 _ _ _ rfl).elim | exact (h6 _ _ _ rfl).elim | exact (h7 _ _ _ rfl).elim | rfl

theorem normB_W (ρ : Env) (t : Tm) : (normB t).W ρ = t.W ρ := by
  simp only [normB]
  split
  · rfl
  · rw [norm_W, Tm.W, sextB_eval]; rfl

end


theorem pathLits_sound {ρ : Env} {P : Path} (hP : P.Holds ρ) :
    ∀ q ∈ pathLits P, q.1.W ρ = q.2 := by
  intro q hq
  simp only [pathLits, List.mem_filterMap] at hq
  obtain ⟨⟨f, b⟩, hm, hf⟩ := hq
  have hB := hP _ hm
  split at hf
  · rename_i _ e z heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    split at hf
    · subst_vars
      split at hf
      · rename_i c k t hl
        split at hf
        · subst_vars
          cases hf
          simp only [Tm.B_br, evalBr, Tm.W_lit, beq_iff_eq] at hB
          have := lin_eval ρ e
          rw [hl, hB] at this
          simp only [LinW.eval, LinW.evalT] at this
          show t.W ρ = -c
          generalize Tm.W ρ t = x at this ⊢
          bv_omega
        · cases hf
      · cases hf
    · cases hf
  · cases hf

theorem litSubst_hit {ρ : Env} {L : List (Tm × Word)} (hL : ∀ q ∈ L, q.1.W ρ = q.2) {t : Tm}
    {q : Tm × Word} (h : L.find? (fun q => q.1 == t && t.isW) = some q) :
    (Tm.lit q.2).eval ρ = t.eval ρ := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨h1, hw⟩ := hp
  rw [Tm.eval_of_isW hw, ← hL q hm, h1]; rfl

theorem litSubst_eval {ρ : Env} {L : List (Tm × Word)} (hL : ∀ q ∈ L, q.1.W ρ = q.2) :
    ∀ t : Tm, (litSubst L t).eval ρ = t.eval ρ := by
  intro t
  induction t <;>
  · unfold litSubst
    cases h : L.find? _ with
    | some q => exact litSubst_hit hL h
    | none => simp only [h, Tm.eval, Tm.B, Tm.W, Tm.M, *]

theorem litsP_W {ρ : Env} {P : Path} (hP : P.Holds ρ) (t : Tm) : (litsP P t).W ρ = t.W ρ := by
  simp only [litsP]
  split
  · rfl
  · rw [Tm.W, litSubst_eval (pathLits_sound hP)]; rfl



theorem eqUnder_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {ρ : Env} :
    ∀ n P a b, eqUnder dec n P a b = true → P.Holds ρ → a.W ρ = b.W ρ := by
  intro n
  induction n with
  | zero => intro _ _ _ h; simp [eqUnder] at h
  | succ n ih =>
    intro P a b h hP
    simp only [eqUnder, simpWithLits_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | (((h | h) | h) | ⟨-, h⟩) | h
    · have := congrArg (Tm.W ρ) h
      rwa [norm_W, norm_W] at this
    · have := congrArg (Tm.W ρ) h
      rwa [norm_W, norm_W, simpP_W hdec hP, simpP_W hdec hP] at this
    · have := congrArg (Tm.W ρ) h
      rwa [normB_W, normB_W, norm_W, norm_W, simpP_W hdec hP, simpP_W hdec hP, litsP_W hP,
        litsP_W hP] at this
    · have := hdec ρ P _ true h hP
      rw [norm_B, Tm.B_br, evalBr, beq_iff_eq, norm_W, norm_W, simpP_W hdec hP,
        simpP_W hdec hP] at this
      exact this
    · have := hdec ρ P _ true h hP
      rw [norm_B, Tm.B_br, evalBr, beq_iff_eq, normB_W, normB_W, norm_W, norm_W, simpP_W hdec hP,
        simpP_W hdec hP, litsP_W hP, litsP_W hP] at this
      exact this
    · split at h
      · rename_i c _
        simp only [Bool.and_eq_true] at h
        have hl := litOf_B ρ (norm c)
        cases hb : (litOf (norm c)).1.B ρ == (litOf (norm c)).2
        · apply ih _ a b h.2
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp only; revert hb; cases (litOf (norm c)).1.B ρ <;> cases (litOf (norm c)).2 <;> simp
          · exact hP q hq
        · apply ih _ a b h.1
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · simp only; revert hb; cases (litOf (norm c)).1.B ρ <;> cases (litOf (norm c)).2 <;> simp
          · exact hP q hq
      · cases h

theorem resolveP_ld {dec : Path → Tm → Option Bool} (hdec : DecSound dec) : LdSound (resolveP dec) :=
  fun _ _ op m a hP => resolveP_eval hdec hP op m a

end NoCompiler.Rel
