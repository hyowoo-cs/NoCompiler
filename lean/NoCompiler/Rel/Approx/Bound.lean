/-!
# The least error bound a check accepts (a report, not trusted)

`minEps` searches a check that is monotone in its bound (error-bounded equivalence, `Approx`):
the least accepted bound, to within a factor `1 + 2^-12`.
-/
namespace NoCompiler.Rel.Approx

/-- The least `ε` the check accepts, to within a factor `1 + 2^-12`, if one up to `2^64` does: the
    check is monotone in `ε` (each bound it proves is compared with `ε`, and the hints do not
    depend on it), so a search on the power of two, then bisection. -/
def minEps (ok : Rat → Bool) : Option Rat :=
  let p2 : Int → Rat := fun k =>
    if 0 ≤ k then ((2 ^ k.toNat : Nat) : Rat) else 1 / ((2 ^ (-k).toNat : Nat) : Rat)
  -- the least `k` with `ok (2^k)`, given `ok (2^b)` and not `ok (2^a)`
  let rec least (a b : Int) : Nat → Int
    | 0 => b
    | f + 1 =>
      if b - a ≤ 1 then b else
      let m := (a + b) / 2
      if ok (p2 m) then least a m f else least m b f
  let rec bis (a b : Rat) : Nat → Rat
    | 0 => b
    | f + 1 => let m := (a + b) / 2; if ok m then bis a m f else bis m b f
  if !ok (p2 64) then none
  else if ok (p2 (-160)) then some (p2 (-160))
  else
    let k := least (-160) 64 20
    some (bis (p2 (k - 1)) (p2 k) 12)

def boundStr : Option Rat → String
  | some q => s!"{q.num}/{q.den}"
  | none => "none"

end NoCompiler.Rel.Approx
