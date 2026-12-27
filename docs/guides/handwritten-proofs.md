# Hand-written proofs

The checkers decide memory safety and equivalence. They do not decide:

- what a function *computes*;
- a goal a checker cannot settle.

You can prove these by hand in Lean, on top of what the checker already gave you. The example is
[`examples/lean/LeanExamples/SumCorrect.lean`](../../examples/lean/LeanExamples/SumCorrect.lean):

| Theorem | Statement | Proof |
| --- | --- | --- |
| `sum_safe` | `sum` meets its signature: memory safe, terminating, callee-saved registers preserved | the typed checker accepts `sum`; no hand work |
| `sum_correct` | the value `sum` returns is the sum of its `n` words modulo 2^64 | by hand, reusing `sum_safe` |

The theorem is about the machine code itself:

- A hand proof adds a property of the original program.
- It never replaces the program by a specification.

## Resume an equivalence proof

From a checkout, try the [RV64 parity example](../../examples/equivalence/goals).

```sh
nocompiler equiv prove examples/equivalence/goals/parity_l.s:parity_l \
  examples/equivalence/goals/parity_r.s:parity_r \
  --outs a0 --strategy path --kernel-only --keep proof
```

1. If the report says `unresolved-obligations`, open the files named by `goals_file` and
   `lemma_slots`. Existing goal files are preserved, so a subsequent run may use a subdirectory.
2. Read the path literals and the hypotheses after `goal_unfold`. In this example the low bit
   of a word agrees with the low bit of its square. Copy the helper `low_bit_sq` from
   [parity.lean](../../examples/equivalence/goals/parity.lean) before the generated theorem.
   Replace its `sorry` with the lines following `goal_unfold` in `low_bit_parity`.
3. Run `diagnostic.lean.check` to check the file in the selected Lake project. Lean may accept
   placeholders with a warning. NoCompiler requires a completed proof.
4. Inside `(goal goal_1 ...)`, after the closing parenthesis of `(lits ...)`, insert
   `(proof lean goals.slots.lean goal_1)`. The path is relative to the lemma file.
5. Run `diagnostic.rerun` from the same directory with the same environment. Verify the final
   theorem, scope and assumptions. Preserve the observations and preconditions throughout.

The [OctoMap tutorial](../../tutorial/octomap.md) applies this workflow to AArch64.
For a rejected RV64 safety check, `--export-lean OUT.lean --export-rejected` exports available
definitions for hand proofs. The export leaves the rejection in force.

## 1. The function and what the checker proves

### 1.1 The function as Lean data

`sum` is clang's RV64 output for summing `n` 64-bit words at `ρ`. It is nine instructions at `0x1000`, with
one loop. As Lean data:

| Name | Contents |
| --- | --- |
| `code : Code` | the nine instruction words at base `0x1000` |
| `sig : Sig` | `a0 = ρ`, `a1 = n`, a read-only borrow `ρ ↦ bytes[8n]`, `8 ∣ ρ`, and some integer returned in `a0`. It says nothing about *which* integer. |
| `fn : Fn` | the checker's input: the signature, the loop (head, last instruction, measure) and a type at each instruction |
| `D : Dom` | the code region `[(0x1000, 36)]` |

### 1.2 The checker's theorem

The checker runs inside Lean. Its soundness theorem turns the run into the semantic statement:

```lean
theorem fn_checked : fn.check code = true := by decide

theorem sum_safe (T : TokEnv) : Meets code D fn.entry T sig :=
  Fn.check_sound_leaf fn code T fn_checked rfl
```

`Meets code D entry T sig` unfolds to `VerifiedImg code D entry (sig.spec T)`:

```lean
def VerifiedImg (c : Code) (D : Dom) (entry : Word) (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Exec c (sp.perm a s) D (sp.Done a s) s
```

From every entry state `s` that meets the precondition, every run:

- stays within the permission `sp.perm a s`;
- leaves `D`;
- is `Done`: it returned with the postcondition and the frame.

`Exec` is the inductive "every run reaches a final state satisfying `Q`". Termination comes from it
([specification/memory-safety.md](../specification/memory-safety.md)).

### 1.3 In a real project

You do not write `fn` by hand. `nocompiler safe prove FILE.s --image LINKED.elf --export-lean OUT.lean`:

- exports it with the code words from the linked image;
- proves the `Meets` theorem.

## 2. The property to prove

The value, in plain Lean over the entry memory:

```lean
def sumTo (mem : Word → Byte) (p : Word) : Nat → Word
  | 0 => 0
  | k + 1 => read64 mem (p + BitVec.ofNat 64 (8 * k)) + sumTo mem p k
```

The goal starts from the same entries as `sum_safe`. Every run ends:

- `Done`, *and*
- with `a0 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat`.

```lean
theorem sum_correct (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (sig.spec T).Done a s0 s ∧
        s.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) s0
```

- The hypotheses are those of `VerifiedImg`.
- The conclusion strengthens its `Exec` goal.

## 3. Reuse the checker's result, add an invariant

### 3.1 Steps

1. Use the `Exec` from `sum_safe`.
2. Obtain `PointsHold` from the same accepted type annotations.
3. `Exec.refine_cutpoints` keeps the original exit guarantee and supplies a concrete finished run.
4. Use `consume_segment` and `segment_vcs` to prove each path's Lean postcondition.

Each accepted segment returns a concrete prefix and a strictly shorter suffix leading to the same final
state.

### 3.2 The segments of `sum`

**Entry segment.** It initializes the accumulator.

- Its zero-length path goes straight to the epilogue.
- Its other path establishes the loop-head predicate at `k = 0`.

**Loop head.** `At s0 k u` says:

- `a0 = ρ + 8k`;
- `a1 = n − k`;
- `a2 = sumTo … k`.

One iteration:

- `uniCheck_sound` derives `a1 ≠ 0` from the checked type, so there is a word left to sum.
- The symbolic iteration reads the word from the segment's entry memory and keeps that memory unchanged.
- The taken branch reestablishes `At` at `k + 1`.
- The fallthrough branch proves that `k + 1 = n`.

**Epilogue.** It moves the completed sum to `a0` and returns outside the code region.

**Composition.** The proof composes the segments by induction on the number of steps left in the concrete
run supplied by the checker.

### 3.3 Other lemmas

| Lemma | Use |
| --- | --- |
| `PointsHold.refine` | stepwise preservation proofs. It supplies the checked source type and the memory frame outside the entry write permission. |
| `sum_correct_nat` | restates the result over `Nat` (`Σ_{i<n} mem[ρ + 8i] mod 2^64`) through `sumTo_toNat` |

## 4. Check it

```sh
cd lean && lake build LeanExamples.SumCorrect
nocompiler proof check examples/lean/LeanExamples/SumCorrect.lean --theorem LeanExamples.SumCorrect.sum_correct
```

`proof check`:

- compiles the theorem as its own module;
- audits it in a separate Lean process;
- lists the axioms the theorem uses in its report.

The result is `not-established` with `reason: audit-failed` for:

- `sorry`;
- a user `axiom`;
- any compiler axiom under `--kernel-only` ([trust.md](../trust.md)).

## 5. Writing your own

### 5.1 Steps

1. Get the `Meets` theorem from the tool (`safe prove … --export-lean`), not by hand.
2. State the property as `Exec … (fun s => Done ∧ P s) s0` under the same hypotheses as `VerifiedImg`.
3. Write a Lean invariant at the cutpoints. Use the generated entry, loop, and return path obligations to
   establish the invariant and the final property.
4. Keep the program as it is.
   - A functional specification next to the code is fine.
   - Replacing the original by a specification in an original-vs-optimized comparison is not.

### 5.2 Other places a hand proof plugs in

Every such hand proof is a *residual goal* of a checker.
[lean-library.md](lean-library.md#5-residual-goals) maps the command-line features to the library form.

**A region of a replacement**
([specification/replacement.md](../specification/replacement.md#3-the-region-theorem)). Either:

- `equiv prove ORIG.elf CAND --function FUNC --region-proof FUNC=Module.theorem`; or
- `proof export ORIG.elf:FUNC CAND.s`, then
  `proof check FILE --theorem T --for ORIG.elf:FUNC --candidate CAND.s`.

**One RV64 function whose candidate leaves caller-saved registers different.** The obligation observes the
ABI outputs and callee-saved registers (`RegionEqV … obsV`).

1. `proof export … --name NAME`.
2. `nocompiler equiv prove ORIG.elf CAND.s --function FUNC --name NAME --overwrite --region-proof FUNC=MODULE:THEOREM`.
   `MODULE` imports `<ROOT>.NAME.Region` (`--module-root ROOT`).

**Goals the relational checker cannot decide**
([implementation/relational-checker.md](../implementation/relational-checker.md#9-hand-supplied-lemmas-and-goals)).

## 6. Generating segment obligations

### 6.1 `consume_segment` and `segment_vcs`

1. Supply to `consume_segment`:
   - the cut addresses with their visit counts;
   - the registers to observe;
   - an ordinary Lean postcondition.
2. In the resulting `SegmentVC` goal, use `segment_vcs`. It computes the actual explored paths and checks the
   projected list in Lean.

Each path gets its own goal with:

- the concrete endpoint `u`;
- its control and memory facts;
- register facts `r0`, `r1`, … in the requested order;
- branch facts `b0`, `b1`, … in path order (most recent branch first).

The tactic does not need an expected symbolic state from the proof author.

### 6.2 Cutpoint obligations

`Exec.refine_cutpoints` generates:

- the entry invariant;
- the obligation to advance from a cut or establish the final postcondition.

It reuses the checked execution's safety, termination, and original postcondition.

### 6.3 Seeds from checked types

`translatePointSeed_of_point` accepts:

- a list of ordinary terms checked by `uniCheck`;
- a partial translator into segment terms;
- a proof that each successful translation preserves truth between the two valuations.

If any translation fails, the entire seed is rejected.

`pointSeed_of_point` is a register-rebasing instance for the unary fragment:

- Each referenced function-entry register needs an expression equal to its original value.
- Current registers come from the reached state.

Other inputs:

- Untyped segments can supply a sound path directly, including an empty one.
- `consume_seededWith` also accepts an existing path decider and load resolver with their soundness proofs.

### 6.4 Two segments

- `consume_pair` gives two independently explored segments to a Lean relation.
- The right obligations may use the concrete left endpoint.

### 6.5 Examples

| Example | What it uses |
| --- | --- |
| Sum | its preservation VC uses the checked unsigned bound on its loop count |
| Pack | checked address facts discharge `disjP`; `disjointFootprints_sound` gives concrete region disjointness |
| AsyncLoop | composes the `consume_pair` obligations with `Core.pairedLoop` |
| UnrollTwo | the same VC generation for either update width, including the zero entry and the odd tail |

## 7. Framing endpoints and calls

### 7.1 Endpoint frames

The generated endpoint frame describes agreement with the memory underneath the explored stores.

- `endpointMemoryFrame` identifies that memory using an equality supplied by the preceding cut. The memory
  can be:
  - the segment entry; or
  - a fresh memory produced by a checked summary.
- The frame describes the prefix to the chosen cut, including a cut reached again at the starting PC.
- The store terms may omit writes whose effects were overwritten.

`CoveredPrefix` is the separate evidence for all ordinary writes:

- It counts even overwritten stores.
- It requires a supported instruction footprint and coverage proof at every step in the supplied prefix.

### 7.2 Cut rules

**`WriteFrame.after_cut`.** PackCorrect uses it in two steps:

1. It establishes the packed words.
2. It transports their predicate across the scratch segment using `WriteFrame.after_cut`.

- The packing segment stops before scratch. Its footprint excludes that later store.
- The epilogue is checked separately.

**`reach_after_cut`** lifts the same rule to two certified executions. The suffix footprint may depend on the
intermediate state.

**`reach_effect_bind`** works over any existing `Core.Reach` step relation with a memory projection.

- The certified prefix and suffix each select an outcome and supply that outcome's endpoint frame.
- The normal continuation receives the union of the two footprints. It can transport a predicate using the
  suffix frame.
- An unsupported outcome from either phase needs its own checked continuation. The rule supplies no frame
  for that outcome's unsupported phase.

### 7.3 Calls

**Return frame.**

- The callee exports its narrow endpoint frame through `Spec.refineReturn`.
- `VerifiedImg.call_with_return_frame` uses this frame in the normal-return continuation.
- On early exit it retains the checked permission frame.
- Example: PackCorrect's caller receives the 24-byte frame even though the stack permission covers 32 bytes.

**`VerifiedImg.call_then_frame`** applies the cut rule after a summarized call:

1. Use the callee's postcondition to establish the fresh memory predicate at normal return.
2. Supply a certified suffix with its endpoint frame.
3. Supply a disjointness proof for the predicate's read regions.

- The suffix can use a footprint selected at the return state.
- Early exit runs its own continuation with the checked permission frame.

## 8. Replaying a segment produced by Rust

### 8.1 Steps

1. Emit an untrusted derivation for a linked RV64 range:

   ```sh
   nocompiler equiv dev segment --image fn.elf:0x1000:32 --cut 0x101c:1 --emit-lean Segment.lean
   ```

2. Check it from the Lean workspace: `lake env lean Segment.lean`.
3. Use `consume_replay` with the artifact's `checked` theorem and `segment_vcs` to prove an ordinary Lean
   postcondition of the concrete prefix. It returns the remaining concrete run with strictly fewer steps.

### 8.2 What is replayed

The certificate records:

- the PCs and fetched instruction words;
- branch choices;
- stop boundaries.

Lean replays the supplied tree with the decoded local semantics:

- A branch may supply both sides, or one side and a decision checked under its path.
- A cut must match the declared arrival schedule.
- A missing step, unsupported instruction, or exhausted fuel causes replay to fail.

### 8.3 Options of `equiv dev segment`

| Option | Effect |
| --- | --- |
| `--base`, `--words` | raw instruction words instead of an image |
| `--image FILE:START:SIZE` | a region of an ELF file ([8.5](#85-mixed-width-elf-files)) |
| `--entry` | start at an internal cut |
| `--fuel` | bound instructions per path |
| `--prune-constants` | propose a particular branch |
| `--choose PC:BOOL` | propose a particular branch; can be paired with `--seed` |
| `--seed` | a seed in the relational term syntax, for example `x11 != 0` |
| `--arithmetic` | the existing arithmetic decider for local branches |
| `--resolve-loads` | path-aware load resolution |
| `--hand-witnesses MODULE[:NAMESPACE]` | imports an existing `hand : HandRefs` and `hand_ok : HandOk hand` and wires them into the branch and load checks |
| `--auto-witnesses` | search for branch decisions ([8.6](#86-automatic-witnesses)) |
| `--namespace` | lets multiple independently generated plans be imported together |

By default the producer splits branches.

**Seeds.**

- The artifact certifies replay **under** the seed.
- To apply the result, supply evidence that the seed holds at the actual entry state, for example from
  `translatePointSeed_of_point`.

**Deciders.** Lean users can supply other sound deciders and load resolvers to `consume_replayWith`.

### 8.4 Scope

- The proof route is parameterized by `Gen.Isa` and `Gen.Sym`.
- The CLI producer currently targets RV64.
- The replayer has no internal call-summary nodes. An unsupported transfer can be an explicit cut followed by
  a separate verified call rule.
- `exploreSegment` remains available for Lean discovery.

### 8.5 Mixed-width ELF files

`--image FILE:START:SIZE` selects an aligned region of ordinary RV64 instructions in a static little-endian
ELF64 executable.

- Selection uses executable file-backed PT_LOAD addresses.
- Other parts of the image may contain compressed code.

The emitted `certified` theorem combines:

- the replay check;
- a separate kernel check of the selected bytes and instruction widths, using a tree over the original file
  and the Lean ELF header parser.

A changed selected encoding or mapping fails this check.

Lemmas for larger runs:

| Lemma | Use |
| --- | --- |
| `consume_replaySliceWith` | a larger concrete integer run whose fetch agrees with the certified region |
| `replayElfBound_bindB` | in a mixed image, with the image's fetch agreement |
| `consume_bound_mixed_replay` | then obtains a prefix in the mixed semantics |

A deployment proof still supplies any necessary loader and instruction memory protection premises.

### 8.6 Automatic witnesses

`--auto-witnesses` searches for per-occurrence branch decisions from the current symbolic state and facts.

- Seeds use the existing `--seed` syntax.
- The Lean translation bridge can obtain their concrete truth from checked types (`replayPrefix_of_point`).
- Search inputs: common word arithmetic, comparisons, and entry-memory loads.
- It uses bounded SMT queries when graph matching does not settle a branch.
- Unknown results leave both branches in the tree.

Soundness:

- Arithmetic proposals must pass the Lean decider at the exact tree occurrence.
- If Lean cannot establish a proposal, the artifact reports unsupported replay.
- External solver answers carry no proof authority.

Omit `--auto-witnesses` to request the conservative producer.

### 8.7 Through summaries

At a call or block boundary, use `replay_summary_replay`:

1. Feed the existing checked `Reach` proof through `ReplaySummary.of_reach`.
2. A normal continuation receives the summary postcondition and endpoint frame. It can use those to
   discharge the suffix seed.
3. Alternate prefix paths and early summary exits require their own ordinary Lean postconditions.

How the actual run is consumed:

| Part | Consumes |
| --- | --- |
| first replay | a strict prefix of the actual run |
| summary | its checked portion of that same run |
| suffix | returns the remaining run, with progress |

Examples: `LeanExamples.PackCorrect.replay_verified_pack_call` and
`LeanExamples.PackCorrect.replay_pack_block`.

## 9. Generate and verify a replay bundle

`nocompiler equiv cert replay` (also `nocompiler-rel cert replay`):

- produces a Lean bundle from the actual linked ELF;
- checks it in the same command.

### 9.1 A single returning segment

Run from the repository root, after building `NoCompiler.ISA.RV64.Rel.Composition.Replay.Workflow` with
Lake:

```sh
nocompiler equiv cert replay --elf examples/deployment/rv64-add3_l.elf \
  --range 0x100078:8 --name Leaf --out leaf-replay
nocompiler equiv cert replay --recheck --out leaf-replay
```

### 9.2 Plan options

One plan on the command line:

| Option | Meaning |
| --- | --- |
| `--range START:SIZE` | the plan's range |
| `--name` | the plan's name (default `Segment`) |
| `--entry PC` | optional; defaults to the range start |
| `--cut PC:VISITS` | repeatable; the arrival schedule |
| `--seed TERM` | repeatable; existing relational term syntax |
| `--fuel STEPS`, `--auto-witnesses`, `--resolve-loads`, `--arithmetic`, `--prune-constants`, `--choose PC:BOOL`, `--hand-witnesses MODULE[:NAMESPACE]` | the corresponding segment options (the same options as `equiv dev segment`) |

### 9.3 Plans file

Several plans come from `--plans FILE.toml`: one `[[plan]]` table each, in composition order.

```toml
contract = "pack-workflow.lean:PackWorkflow.contract"   # optional, two plans
[[plan]]
name = "PackEntry"
range = "0x201c:4"
cuts = ["0x2000:1"]
fuel = 1
[[plan]]
name = "PackContinuation"
range = "0x2020:8"
fuel = 2
seeds = ["ld(M0, sp - 32) == 0"]
cuts = ["0x2028:1"]
choose = ["0x2024:false"]
```

- A plan table also takes `entry`, `hand_witnesses`, and the booleans `auto_witnesses`, `resolve_loads`,
  `arithmetic`, `prune_constants`.
- Hand witness modules must be available in the Lean project. The audit includes their decision and load
  soundness theorems.
- A seed is a concrete proof obligation when a caller uses the plan.

### 9.4 Two plans around a summary

1. List the prefix plan first and the suffix plan second.
2. Set `contract = "FILE.lean:Namespace.contract"` (relative to the plans file).
3. In that Lean source, import `ReplayPlans` and define an ordinary
   `ReplayWorkflow.Contract PrefixName.plan SuffixName.plan`.

Each plan contains:

- the generated instructions;
- the exact arrival schedule;
- the seed;
- the decision/load configuration;
- the replay tree.

The contract supplies:

- the enclosing `Code`, domain and caller inputs;
- a `Pipeline` with:
  - the two per-path VCs;
  - a `ReplaySummary` obtained from the existing verified call or block theorem;
  - the alternate/early predicates.

The final theorem quantifies over the caller's input type. That type can carry the concrete entry facts and
other semantic premises.

Example: the [Pack bridge](../../crates/nocompiler-rel/tests/pack-workflow.lean) for the existing verified
packing call. Its continuation uses the packed contents to establish the checked seed for the suffix.

### 9.5 The output directory

Generation creates a new output directory. It retains:

- `image.elf` and its SHA-256;
- `ReplayImage.lean`, `ReplayPlans.lean`, the optional `ReplayContract.lean`, `ReplayVerified.lean`;
- the Lean logs.

The generated sources refer to the bundle's ELF by relative path.

### 9.6 Recheck

`--recheck`:

- recompiles the sources;
- checks the saved words and schedules against that ELF;
- audits the final theorem transitively.

Running:

- It uses existing compiled imports in the project selected by `--lean-dir`.
- It checks one module at a time.
- `--timeout` and `--mem` bound each module.

On failure, it reports the phase and retains the available logs. Phases: generation, ELF or schedule check,
contract elaboration, enclosing-image check, audit.

### 9.7 Limits

- Static little-endian RV64 ELF64, with ordinary four-byte instructions in selected executable file-backed
  ranges.
- The summary bridge currently requires its entire enclosing contiguous `Code` to bind to the same ELF.
- The kernel-only audit accepts `propext`, `Classical.choice`, and `Quot.sound`.
- In contrast to the portable Person handoff, these require the lower-level Lean interfaces:
  - sparse enclosing code;
  - proofs depending on existing native-check axioms.
- Independent plans can still cover separate ELF ranges in one bundle.
