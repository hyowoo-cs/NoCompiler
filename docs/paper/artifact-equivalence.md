# Artifact guide: "Not Only Compilers, But Also LLMs" (equivalence paper)

This guide maps the paper's definitions and theorems to the Lean development and lists how to check them.
The paper refers to it once; Lean names, namespaces and commands live here, not in the paper.

## Where things are

- Lean library: `lean/` (Lake project; build with `lake build` from `lean/`).
- Relational checkers (shared part): `lean/NoCompiler/Rel/`; RV64 instances: `lean/NoCompiler/ISA/RV64/Rel/`.
- Type system (memory-safety paper): `lean/NoCompiler/ISA/RV64/Typed/`.
- Whole-program refinement and replacement: `lean/NoCompiler/Deployment/`.
- Unzip case study: `benchmarks/optimization/unzip/` (README: hypotheses and build; `lean/elf.sh`, then `lake build Unzip.Prog.Proc` one module at a time).
- Examples used in the overview: `examples/equivalence/sum.s`, `examples/equivalence/sum_endptr.s`.
- Benchmarks and results: `benchmarks/equivalence/`.

The labels below are the LaTeX labels of the paper (e.g. `thm:total` is "Theorem (Total equivalence)").

## Definitions and theorems

| Object | In the paper | Lean |
| --- | --- | --- |
| meeting a signature | Definition `def:meets` | `Meets`, `VerifiedImg` |
| type-checker soundness | Theorem `thm:typed` | `Fn.check_sound` |
| finished run | Definition `def:run` | `Run` |
| observation | Definition `def:obs` | `Obs`, `Obs.Eq` |
| partial equivalence | Definition `def:pe` | `RelEntry`, `PartialEquiv` |
| total equivalence | Theorem `thm:total` | `equiv_of_meets` |
| on the original's inputs | Theorem `thm:sigleft` | `equiv_of_sig_left`, `sigWeaker`, `sigWeaker_sound`, `sigPreOk2` |
| regions, input bounds | Definition `def:pre` | `RegionsOk`, `InputsOk`, `PreN` |
| reached states typed | Lemma `lem:reach` | `reach_inv`, `uniOkWith`, `equiv_of_typed` |
| terms, paths | Section `sec:paths` | `Tm`, `Path.Holds`, `DecSound` |
| cut, certificate | Definition `def:cut` | `Cut`, `Cert` |
| path checker | Theorem `thm:check` | `checkWith`, `checkWith_sound`, `check_sound` |
| linear form, atom | Definition `def:lin` | `Lin`, `Atom`, `vals`, `wfTab` |
| representation | Definition `def:drep` | `DRep` |
| symbolic step | Lemma `lem:dstep` | `dStep_spec`, `dLoad_spec`, `memOf_outside` |
| DAG certificate | Definition `def:dagcert` | `DagCert`, `DagCertN`, `dagCheck` |
| DAG checker | Theorem `thm:dag` | `dag_sound` |
| exploration | Lemma `lem:explore` | `explore_sound`, `exploreOut` |
| agreement of paths | Definition `def:agree` | `PairsAgree` |
| bit-vector equivalence | Theorem `thm:bv` | `bv_equiv` |
| carries | Lemma `lem:carry` | `carry_ult`, `carry_nat`, `carry_ovf`, `mkOvf_spec` |
| overflow atom | Definition `def:ovf` | `Atom.ovf` |
| column split | Lemma `lem:split` | `split_div`, `split_mod`, `col_split`, `and_split` |
| folding a low part | Lemma `lem:fold` | `sub_and_eq`, `and_add_mul`, `unfoldLow_spec` |
| disjoint or | Lemma `lem:or` | `or_eq_add`, `disjoint_spec` |
| bounds | Definition `def:bounds`, Lemma `lem:bounds` | `atomBound`, `linBound`, `wfTabN`, `bounds_hold`, `linBound_spec` |
| normalizers | Theorem `thm:norm` | `NormOK`, `norm_ok` |
| rule | Definition `def:rule` | `Pat`, `Rule`, `Rule.Valid` |
| rule matching | Appendix `app:details` | `divide_spec`, `pmatch_spec`, `pickRule_spec` |
| normalizing checker | Theorem `thm:dagn` | `dagN_sound` |
| reordered nests | Theorem `thm:reorder` | `ReorderCert`, `ReorderCert.check`, `ReorderCert.sound`, `SumSpec`, `MapSpec` |
| modular gaps, tables | Section `sec:reorder` | `GapRow.ok`, `gapRows_ok`, `TabNOk` |
| whole program | Theorem `thm:whole` | `wholeProgramRefinement`, `refineMR`, `refineMM`, `Core.TotalRefine`, `stepM`, `EnvLocal` |
| generic core and instances | Section `sec:replace` | `Rel.Replacement.MixedMach`, `refineMM` (`lean/NoCompiler/Rel/Replacement/MultiRegion.lean`); instances `ISA/AArch64/Rel/Replacement/MultiRegion.lean`, `ISA/Armv7EM/Rel/Replacement/MultiRegion.lean`, `Deployment/Replacement/InPlace/RV64/`; start-up: `Deployment/Linux/RV64/Coupled.lean`, `Deployment/Linux/AArch64/Coupled.lean`, `Deployment/BareMetal/Armv7EM/Reset.lean` |
| generated whole-program theorems | Section `sec:replace` | RV64/AArch64 Linux: `l4_contracts` (e.g. `lean/Tests/Generated/Caller2A64/Main.lean`); AArch64 certificate / Thumb-2 firmware: `RelCheck.deployed_l4` (`crates/nocompiler-rel/src/deployment/image/thumb-verify-l4.lean.in`, `Tests.Rel.ThumbTypedReplacement.typed_l4`); see `docs/specification/replacement.md` §8 |
| unzip crc32 region | Section `sec:unzip` | `NoCompiler.Unzip.Code.crc32_region_equiv`, `crc32_region_refines` (`benchmarks/optimization/unzip/lean/Unzip/Equiv.lean`) |
| unzip linked files | Section `sec:unzip` | `NoCompiler.Unzip.Elf.crc32_elf` (`Unzip/Elf.lean`) |
| unzip `.text` and process | Section `sec:unzip` | `NoCompiler.Unzip.Prog.unzip_text`, `unzip_text_elf`, `unzip_proc`, `unzip_proc_elf`; opt-in kernel binding `unzip_text_elf_bound`, `unzip_proc_elf_bound` (`UnzipBind/Final.lean`) |
| lockstep | Appendix `app:elf` | `lockstep_step`, `lockstep_steps`, `lockstep_refine` |
| control-flow scan | Appendix `app:elf` | `cfiOk`, `DynHyp`, `cfiHyp_of_scan`, `avoid_of_cfi` |
| placement | Appendix `app:elf` | `Seg.ofOutOfPlace`, `typedSegOutOfPlace`, `PhdrHyp`, `totalRefine_trans`, `scanR_of_avoid`, `DynAvoid` |
| remaining hypotheses | Appendix `app:elf` | `stackOk`, `deadWStepHyp_of_scan`, `FaultFreeS`, `TermS`, `CallHyp`, `MissRestM`, `SysMissHyp`, `PairJumpCoverage`, `JumpEdgesCover` |
| object link | Section `sec:replace` | `link_words_congr`, `callPair_exec` |
| convolution | Theorem `thm:conv` (Appendix `app:conv`) | `conv_fn`, `conv_fn_obj`, `convObj_link`, `fast_same`, `fallback_fast`, `fallback_orig`, `hand_over` |

## Axioms

The paper states the trusted base in its body: the checks are evaluated natively, so the theorems trust the
Lean compiler in addition to the kernel; where the bit-blaster is used, its certificate checker is also
evaluated natively. `#print axioms` on the theorems above shows `propext`, `Classical.choice`, `Quot.sound`,
and the auxiliary axioms that `native_decide` / `bv_decide` introduce; the convolution theorems show no
`sorryAx` and rest on their named hypotheses (`Heads`, `RetLeaves`, `RqPre`, `FastObj`).

## Reproducing a check

- Total equivalence of the overview's summation pair:
  `nocompiler equiv prove examples/equivalence/sum.s examples/equivalence/sum_endptr.s --prove`
  (add `--kernel-only` for a kernel-only proof).
- Branchy kernels use the bit-vector route (`--sext`, `--range` give the int32 preconditions).
- See `docs/reference/cli.md` for all commands and `docs/implementation/relational-checker.md` for the
  certificate format.
