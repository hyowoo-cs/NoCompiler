import NoCompiler.ISA.RV64.Rel.BvEquiv
import NoCompiler.Tactic.SignedProduct
import Std.Tactic.BVDecide

/-! `expq_ai.s` computes the same result as `expq_O3.s` for every `a` in [-2^29, 0).

The kernel chains five multiplications, which is too much to bit-blast. On each path of the
baseline, every product becomes an unknown word with three facts: its range, its sign, and that
equal factors give equal products. What is left is shifts and additions, closed by `bv_decide`. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace ExpOnInterval
open NoCompiler NoCompiler.ISA.RV64 NoCompiler.Rel NoCompiler.ISA.RV64.Rel
open NoCompiler.Tactic.SignedProduct

def entry : Word := 0x11158

/-- `expq_O3.s` -/
def baseline : Code := ⟨entry, #[
  0x10000637#32, 0x400005b7#32, 0x00c5053b#32, 0x800007b7#32, 0xfff7871b#32,
  0x02f51263#32, 0x00070693#32, 0x0007089b#32, 0xc0000637#32, 0x02a88833#32,
  0x00160613#32, 0x400002b7#32, 0x02084663#32, 0x02c0006f#32, 0x02a50633#32,
  0x00b60633#32, 0x01f65693#32, 0x0006889b#32, 0xc0000637#32, 0x02a88833#32,
  0x00160613#32, 0x400002b7#32, 0x00085463#32, 0x00060293#32, 0x01028833#32,
  0x43f85293#32, 0x0212d293#32, 0x00580833#32, 0x01f85813#32, 0x00f88863#32,
  0x03188733#32, 0x00b70733#32, 0x01f75713#32, 0x00377793#32, 0x01f75893#32,
  0x4027571b#32, 0x00188893#32, 0x00f8b7b3#32, 0x2aaab8b7#32, 0xaab88893#32,
  0x00f70733#32, 0x0107083b#32, 0x03180733#32, 0x400007b7#32, 0x00085463#32,
  0x00060793#32, 0x00e78733#32, 0x43f75793#32, 0x0217d793#32, 0x00f70733#32,
  0x01f75713#32, 0x00e686b3#32, 0x0016f713#32, 0x01f6d79b#32, 0x00e7b733#32,
  0x70f5b7b7#32, 0x4016d69b#32, 0x00a68533#32, 0x00e5073b#32, 0x89478513#32,
  0x02a706b3#32, 0x00075463#32, 0x00060593#32, 0x00d585b3#32, 0x43f5d613#32,
  0x02165613#32, 0x00c585b3#32, 0x01f5d593#32, 0x00a5853b#32, 0x00008067#32]⟩

/-- `expq_ai.s` -/
def rewrite : Code := ⟨entry, #[
  0x100005b7#32, 0x40000637#32, 0x00b505bb#32, 0x2aaab737#32, 0x02b586b3#32,
  0xaab7071b#32, 0x00c686b3#32, 0x41f6d693#32, 0x02b687b3#32, 0x02d68833#32,
  0x00c787b3#32, 0x00c80833#32, 0x41f7d793#32, 0x41f85813#32, 0x00280813#32,
  0x40285813#32, 0x010787bb#32, 0x02e787b3#32, 0x70f5b737#32, 0x00c787b3#32,
  0x8947071b#32, 0x41f7d793#32, 0x00d787bb#32, 0x43f7d813#32, 0x00178793#32,
  0x010787b3#32, 0x4017d793#32, 0x00b787bb#32, 0x02e787b3#32, 0x00c787b3#32,
  0x41f7d793#32, 0x00e7853b#32, 0x00008067#32]⟩

def dom (code : Code) : Dom := [(entry, 4 * code.words.size)]

/-! ## Products -/

theorem imul_sign (a b : Int) :
    ((0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) → 0 ≤ a * b) ∧
    ((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) → a * b < 0) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Int.mul_nonneg h1 h2
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h1 h2
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Int.mul_neg_of_pos_of_neg h1 h2
    · exact Int.mul_neg_of_neg_of_pos h1 h2

/-- Range and sign of a product of two words that hold 32-bit signed values. -/
theorem mul_facts (a b : BitVec 64) :
    (BitVec.sle 0xffffffff80000000#64 a = true ∧ BitVec.sle a 0x7fffffff#64 = true ∧
      BitVec.sle 0xffffffff80000000#64 b = true ∧ BitVec.sle b 0x7fffffff#64 = true) →
    BitVec.sle 0xc000000080000000#64 (a * b) = true ∧
    BitVec.sle (a * b) 0x4000000000000000#64 = true ∧
    (¬(a = 0xffffffff80000000#64 ∧ b = 0xffffffff80000000#64) →
      BitVec.sle (a * b) 0x3fffffff80000000#64 = true) ∧
    ((BitVec.sle 0#64 a = true ∧ BitVec.sle 0#64 b = true) ∨
      (BitVec.sle a 0#64 = true ∧ BitVec.sle b 0#64 = true) → BitVec.sle 0#64 (a * b) = true) ∧
    ((BitVec.slt 0#64 a = true ∧ BitVec.slt b 0#64 = true) ∨
      (BitVec.slt a 0#64 = true ∧ BitVec.slt 0#64 b = true) → BitVec.slt (a * b) 0#64 = true) := by
  have c0 : (0#64 : BitVec 64).toInt = 0 := by decide
  have c1 : (0xffffffff80000000#64 : BitVec 64).toInt = -2147483648 := by decide
  have c2 : (0x7fffffff#64 : BitVec 64).toInt = 2147483647 := by decide
  have c3 : (0x4000000000000000#64 : BitVec 64).toInt = 4611686018427387904 := by decide
  have c4 : (0xc000000080000000#64 : BitVec 64).toInt = -4611686016279904256 := by decide
  have c5 : (0x3fffffff80000000#64 : BitVec 64).toInt = 4611686016279904256 := by decide
  have e : ∀ z : BitVec 64, z = 0xffffffff80000000#64 ↔ z.toInt = -2147483648 := by
    intro z
    constructor
    · rintro rfl; decide
    · intro h; apply BitVec.eq_of_toInt_eq; rw [h]; decide
  simp only [BitVec.sle, BitVec.slt, decide_eq_true_eq, c0, c1, c2, c3, c4, c5, e]
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨b1, b2, b3⟩ := imul_bounds a.toInt b.toInt (by omega) (by omega) (by omega) (by omega)
  obtain ⟨s1, s2⟩ := imul_sign a.toInt b.toInt
  have hP : (a * b).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul]
    apply Int.bmod_eq_of_le <;> simp <;> omega
  rw [hP]
  exact ⟨b1, b2, b3, s1, s2⟩

/-- What `mul_facts` says about `p = a * b`, for two words in the signed 32-bit range. -/
def Product (a b p : BitVec 64) : Prop :=
  (BitVec.sle 0xffffffff80000000#64 a = true ∧ BitVec.sle a 0x7fffffff#64 = true ∧
      BitVec.sle 0xffffffff80000000#64 b = true ∧ BitVec.sle b 0x7fffffff#64 = true) →
    BitVec.sle 0xc000000080000000#64 p = true ∧
    BitVec.sle p 0x4000000000000000#64 = true ∧
    (¬(a = 0xffffffff80000000#64 ∧ b = 0xffffffff80000000#64) →
      BitVec.sle p 0x3fffffff80000000#64 = true) ∧
    ((BitVec.sle 0#64 a = true ∧ BitVec.sle 0#64 b = true) ∨
      (BitVec.sle a 0#64 = true ∧ BitVec.sle b 0#64 = true) → BitVec.sle 0#64 p = true) ∧
    ((BitVec.slt 0#64 a = true ∧ BitVec.slt b 0#64 = true) ∨
      (BitVec.slt a 0#64 = true ∧ BitVec.slt 0#64 b = true) → BitVec.slt p 0#64 = true)

theorem product (a b : BitVec 64) : Product a b (a * b) := mul_facts a b

/-- Equal factors, in either order, give equal products. -/
def Congruent (a b p c d q : BitVec 64) : Prop :=
  ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) → p = q

theorem congruent (a b c d : BitVec 64) : Congruent a b (a * b) c d (c * d) := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · exact BitVec.mul_comm _ _

section
open Lean Meta Elab Tactic

structure Abs where
  cache : Std.HashMap Expr Expr := {}
  /-- word for the product, its factors over earlier words -/
  prods : Array (Expr × Expr × Expr) := #[]

/-- Rebuild `e` with a fresh word for every nonconstant product, innermost first. -/
partial def abstractMul (e : Expr) : StateT Abs MetaM Expr := do
  if !e.hasFVar then return e
  if let some r := (← get).cache[e]? then return r
  let r ← match e with
    | .app .. => do
      let args ← e.getAppArgs.mapM abstractMul
      let e' := mkAppN e.getAppFn args
      if e.isAppOfArity ``HMul.hMul 6 then
        let (a, b) := (args[4]!, args[5]!)
        match (← get).prods.find? (fun p => p.2.1 == a && p.2.2 == b) with
        | some p => pure p.1
        | none => do
          let p ← mkFreshExprMVar (mkApp (mkConst ``BitVec) (mkNatLit 64))
          modify fun s => { s with prods := s.prods.push (p, a, b) }
          pure p
      else pure e'
    | .mdata _ b => abstractMul b
    | .forallE n d b i => do return .forallE n (← abstractMul d) (← abstractMul b) i
    | _ => pure e
  modify fun s => { s with cache := s.cache.insert e r }
  return r

theorem ite_bool {α : Sort _} (b : Bool) [Decidable (b = true)] (x y : α) :
    (if b = true then x else y) = (bif b then x else y) := by
  cases b <;> simp

/-- Revert the hypotheses and replace every product in the goal by a word `p`, with
    `Product a b p` and the congruences between the products as new hypotheses. -/
elab "abstract_products" : tactic => withMainContext do
  let mut fs : Array FVarId := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if ← isProp d.type then fs := fs.push d.fvarId
  let (_, g) ← (← getMainGoal).revert fs
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  let (t', st) ← (abstractMul t).run {}
  let ws := st.prods
  let word := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let mut hyps : Array Expr := #[]
  for i in [0:ws.size] do
    let (p, a, b) := ws[i]!
    hyps := hyps.push (mkApp3 (mkConst ``Product) a b p)
    for j in [0:i] do
      let (q, c, d) := ws[j]!
      hyps := hyps.push (mkAppN (mkConst ``Congruent) #[a, b, p, c, d, q])
  let mut ty := t'
  for hy in hyps.reverse do ty := .forallE `hP hy ty .default
  let ps := ws.map (·.1)
  let mut all := ty.abstract ps
  for _ in ps do all := .forallE `p word all .default
  let mut vals : Array Expr := #[]
  let mut pairs : Array (Expr × Expr) := #[]
  for (_, a, b) in ws do
    let a := (a.abstract (ps.extract 0 vals.size)).instantiateRev vals
    let b := (b.abstract (ps.extract 0 vals.size)).instantiateRev vals
    pairs := pairs.push (a, b)
    vals := vals.push (← mkAppM ``HMul.hMul #[a, b])
  let mut args := vals
  for i in [0:ws.size] do
    let (a, b) := pairs[i]!
    args := args.push (mkApp2 (mkConst ``product) a b)
    for j in [0:i] do
      let (c, d) := pairs[j]!
      args := args.push (mkAppN (mkConst ``congruent) #[a, b, c, d])
  let new ← mkFreshExprSyntheticOpaqueMVar all
  g.assign (mkAppN new args)
  let (_, n) ← new.mvarId!.introNP (ps.size + hyps.size + fs.size)
  replaceMainGoal [n]
end

/-! ## Paths -/

deriving instance Lean.ToExpr for ROp
deriving instance Lean.ToExpr for RWOp
deriving instance Lean.ToExpr for UOp
deriving instance Lean.ToExpr for ShOp
deriving instance Lean.ToExpr for ShWOp
deriving instance Lean.ToExpr for LdOp
deriving instance Lean.ToExpr for BrOp
deriving instance Lean.ToExpr for Tm

open Lean Meta Elab Command in
/-- `paths NAME CODE` defines the path list of `CODE` as `NAME`, with one definition per path. -/
elab "paths " n:ident c:ident : command => liftTermElabM do
  let ty ← mkAppM ``Option #[← mkAppM ``List #[← mkAppM ``Prod #[← mkAppM ``List #[mkConst ``Tm], mkConst ``Path]]]
  let code ← Term.elabTerm c none
  let e ← mkAppM ``Bv.exploreOut #[code, ← mkAppM ``dom #[code], mkConst ``entry, mkNatLit 4096, ← mkListLit (mkConst ``Reg) [mkConst ``Reg.a0]]
  let some ps ← unsafe evalExpr (Option (List (List Tm × List (Tm × Bool)))) ty e | throwError "no paths"
  let base := (← getCurrNamespace) ++ n.getId
  let elt ← mkAppM ``Prod #[← mkAppM ``List #[mkConst ``Tm], mkConst ``Path]
  let mut cs := #[]
  for p in ps do
    let d := base ++ Name.mkSimple s!"p{cs.size}"
    addAndCompile (.defnDecl { name := d, levelParams := [], type := elt, value := toExpr p, hints := .abbrev, safety := .safe })
    enableRealizationsForConst d
    cs := cs.push (mkConst d)
  addAndCompile (.defnDecl { name := base, levelParams := [], type := ← mkAppM ``List #[elt], value := ← mkListLit elt cs.toList, hints := .abbrev, safety := .safe })
  enableRealizationsForConst base

paths baselinePaths baseline
paths rewritePaths rewrite

open Lean Meta Elab Tactic in
/-- Unfold the definitions made by `paths`. -/
elab "unfold_paths" : tactic => do
  let isPath (n : Name) : Bool := n.getPrefix == ``baselinePaths || n.getPrefix == ``rewritePaths
  for h in (← (← getMainGoal).getDecl).lctx do
    if h.isImplementationDetail then continue
    liftMetaTactic1 fun g => g.withContext do
      return some (← g.replaceLocalDeclDefEq h.fvarId (← deltaExpand (← instantiateMVars h.type) isPath))
  liftMetaTactic1 fun g => g.withContext do
    return some (← g.replaceTargetDefEq (← deltaExpand (← instantiateMVars (← g.getType)) isPath))

theorem baseline_explored :
    Bv.exploreOut baseline (dom baseline) entry 4096 [Reg.a0] = some baselinePaths := rfl
theorem rewrite_explored :
    Bv.exploreOut rewrite (dom rewrite) entry 4096 [Reg.a0] = some rewritePaths := rfl

/-- `a` is a sign-extended word in [-2^29, 0), that is, -1/4 <= a < 0 in Q0.31. -/
def pre (s : State) : Prop :=
  s.reg Reg.a0 = sext32 (s.reg Reg.a0) ∧
  BitVec.sle 0xffffffffe0000000#64 (s.reg Reg.a0) = true ∧
  BitVec.slt (s.reg Reg.a0) 0#64 = true

set_option hygiene false in
macro "unfold_words" : tactic => `(tactic| (
  simp only [Path.Holds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.map_cons, List.map_nil, NoCompiler.Rel.Bv.B_evp, NoCompiler.Rel.Bv.W_evp] at *
  simp only [Bv.evp_var, Bv.evp_lit, Bv.evp_rop, Bv.evp_rwop, Bv.evp_sh, Bv.evp_shw,
    Bv.evp_b2w, Bv.evp_br, List.cons.injEq, and_true, evalR, evalRW, evalSh, evalShW, evalBr, w32,
    bool64, sext32, Bv.srl_bv, Bv.sra_bv, Bv.srl32_bv, Bv.sra32_bv, neg_one_mul, ite_bool] at *))

theorem paths_agree : Bv.PairsAgree pre baselinePaths rewritePaths := by
  intro s hpre l hl r hr hL hR
  replace hpre : pre s := hpre
  obtain ⟨h1, h2, h3⟩ := hpre
  change (entryEnv s).w 10 = sext32 ((entryEnv s).w 10) at h1
  change BitVec.sle 0xffffffffe0000000#64 ((entryEnv s).w 10) = true at h2
  change BitVec.slt ((entryEnv s).w 10) 0#64 = true at h3
  generalize entryEnv s = ρ at *
  simp only [rewritePaths, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  simp only [baselinePaths, List.mem_cons, List.not_mem_nil, or_false] at hl
  repeat' (refine Or.elim hl ?_ ?_ <;> (clear hl; intro hl))
  all_goals
    subst hl
    unfold_paths
    unfold_words
    abstract_products
    simp only [Product, Congruent] at *
    bv_decide (config := { timeout := 300 })

theorem exp_on_interval_equiv :
    PartialEquiv baseline (dom baseline) entry rewrite (dom rewrite) entry pre ⟨[Reg.a0], 0⟩ :=
  Bv.bv_equiv baseline_explored rewrite_explored paths_agree

#print axioms exp_on_interval_equiv

end ExpOnInterval
