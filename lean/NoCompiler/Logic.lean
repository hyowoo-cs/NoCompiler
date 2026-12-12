import NoCompiler.Logic.Integer.Expression
import NoCompiler.Logic.Integer.Constraint
import NoCompiler.Logic.Integer.Presburger
import NoCompiler.Logic.Integer.Search
import NoCompiler.Logic.Integer.Operations
import NoCompiler.Logic.Certificate
import NoCompiler.Logic.BitVec

/-!
`NoCompiler.Logic`: the integer logic the checkers decide in: linear expressions and
constraints, the Presburger queries, the untrusted cutting-plane search and its certificates
(checked by `Cert.check`), and bit-vector helpers. Entry module: imports every
`NoCompiler/Logic/` module.
-/
