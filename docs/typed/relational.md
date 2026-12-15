# Typed results in the relational checker

The relational checker (`nocompiler equiv prove`) on a pair whose two sides carry signatures
(`#: fn …`) uses the typed checker's results in two ways: as **proved facts** (the signatures'
entry facts, `sigPreOk2`; the point types' unary facts at cuts, `uniOkWith`/`equiv_of_typed`),
and as **hints** for the search (sampling, candidate generation). Hints never enter the theorem:
every fact a certificate carries is checked by the Lean checker, and a type-derived fact enters
only through a proved lemma (`sigEntails_sound`, `styEntails_sound`).

## Typed hints

`equiv prove` runs the typed checker on each side with `--export-lean` (the theorem's records)
and `--export-json` (the same content as data). Rust inference reads the JSON
(`certificate/typed.rs`: signature, `regVar`, loops, edge substitutions):

- **Signature-guided sampling.** The entry states of the sample runs are drawn to meet both
  signatures: ranges and residues of single parameters (`16 ≤ n ≤ 128`, `8 ∣ n`), parameters an
  equation defines (`m = 4n + 8`), the other atoms by rejection; a capability's base gets a
  buffer address (AArch64: the buffer is mapped to the capability's length). The right
  signature's precondition is checked on the registers (variables solved from the input
  registers, `a1 = ρ + 8n`). When no such state is found the untyped sampler is used.
  RV64: `cert infer --left-typed FILE.json:FN --right-typed …`; AArch64: `propose` reads
  `Side.types`.
- **Entry-fact candidates.** The precondition's atoms (equations, bounds, power-of-two
  divisibility) and the relations between input registers that share a variable are written
  over the entry registers and appended to the signatures' bounds, filtered by the ISA's
  `sigEntails` (so `sigPreOk2` holds): `a2 = 8·a1` for `m = 8n`, not only power-of-two bounds.

`--no-sty` turns both off. Regression pairs: `crates/nocompiler-rel/tests/typed-hints/`
(`typed-hints.sh`, no Lean).
