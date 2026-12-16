import NoCompiler.ISA.RV64.Rel.Composition.Point
/-! The point facts name a parameter whose input register is overwritten (`Fn.argEnt`).
At the loop head of `sum` (Tests/Rel/SumTotal.lean) `a1` holds the counter `k`, and no
register holds `n`; the unary fact `k ≤ n` (`a1 ≤u` entry `a1`) follows from the point
type `1 ≤ k ≤ n` only through `argEnt`, which binds `n` to the entry `a1`. -/
open NoCompiler NoCompiler.Typed NoCompiler.Logic NoCompiler.Rel NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Typed NoCompiler.ISA.RV64.Rel

namespace Tests.Rel.PointArgs

def sig_sum : Sig :=
  { params := [0, 1], inRegs := [(10, ⟨0, [(1, 0)]⟩), (11, ⟨0, [(1, 1)]⟩)], borrow := [{ cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 0)]⟩, len := ⟨0, [(8, 1)]⟩, mode := .ro, heap := false, fields := [] } }, outFields := [] }], take := [], pre := (.dvd 8 ⟨0, [(1, 0)]⟩), outVars := [2], outRegs := [(10, ⟨0, [(1, 2)]⟩)], give := [], post := .tt, stack := 0 }

def ty_sum_2 : STy := { regs := [(1, ⟨0, [(1, 3)]⟩), (2, ⟨0, [(1, 4)]⟩), (3, ⟨0, [(1, 5)]⟩), (4, ⟨0, [(1, 6)]⟩), (5, ⟨0, [(1, 7)]⟩), (6, ⟨0, [(1, 8)]⟩), (7, ⟨0, [(1, 9)]⟩), (8, ⟨0, [(1, 10)]⟩), (9, ⟨0, [(1, 11)]⟩), (10, ⟨0, [(1, 0), (8, 1), (-8, 34)]⟩), (11, ⟨0, [(1, 34)]⟩), (12, ⟨0, [(1, 35)]⟩), (13, ⟨0, [(1, 36)]⟩), (14, ⟨0, [(1, 16)]⟩), (15, ⟨0, [(1, 17)]⟩), (16, ⟨0, [(1, 18)]⟩), (17, ⟨0, [(1, 19)]⟩), (18, ⟨0, [(1, 20)]⟩), (19, ⟨0, [(1, 21)]⟩), (20, ⟨0, [(1, 22)]⟩), (21, ⟨0, [(1, 23)]⟩), (22, ⟨0, [(1, 24)]⟩), (23, ⟨0, [(1, 25)]⟩), (24, ⟨0, [(1, 26)]⟩), (25, ⟨0, [(1, 27)]⟩), (26, ⟨0, [(1, 28)]⟩), (27, ⟨0, [(1, 29)]⟩), (28, ⟨0, [(1, 30)]⟩), (29, ⟨0, [(1, 31)]⟩), (30, ⟨0, [(1, 32)]⟩), (31, ⟨0, [(1, 33)]⟩)], facts := [(.dvd 8 ⟨0, [(1, 0)]⟩), (.and (.le ⟨0, []⟩ ⟨0, [(1, 4)]⟩) (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 4)]⟩)), (.dvd 16 ⟨0, [(1, 4)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 4)]⟩), (.not (.dvd 18446744073709551616 ⟨0, [(1, 1)]⟩)), (.and (.le ⟨0, []⟩ ⟨-1, [(1, 34)]⟩) (.le ⟨0, []⟩ ⟨0, [(1, 1), (-1, 34)]⟩))], caps := [{ id := 1, cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 0)]⟩, len := ⟨0, [(8, 1)]⟩, mode := .ro, heap := false, fields := [] } }, origin := some 0 }], slots := [], depth := 0 }

/-- `sum` with only its loop head's type (the other points are not queried). -/
def fn_sum : Fn where
  sig := sig_sum
  entry := 0x11120
  size := 9
  regVar := [(1, 3), (2, 4), (3, 5), (4, 6), (8, 10), (9, 11), (18, 20), (19, 21), (20, 22),
    (21, 23), (22, 24), (23, 25), (24, 26), (25, 27), (26, 28), (27, 29)]
  tau := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  loops := [{ head := 2, last := 6, vars := [34], meas := ⟨0, [(1, 34)]⟩ }]
  types := [(2, ty_sum_2)]
  fresh := 42

/-- `n` is named by its entry register `a1` (`0 ≤ 8n`, `ρ + 8n ≤ 2^64` from the borrow);
    `ρ` is not (with `n = 0` the borrow allows `ρ = 2^64`). -/
example : fn_sum.argEnt = [(11, 1)] := by native_decide

/-- `k ≤ n` at the loop head: `¬ (n <u k)`, with `k` in `a1` now and `n` its entry value. -/
example : uniCheck false fn_sum 0x11128#64
    [.bnot (.br .bltu (.var 11) (.hv false 11))] = true := by native_decide

end Tests.Rel.PointArgs
