# CMSIS-DSP f32 verification on AArch64

Use a fresh output path and choose the absolute tolerance before running.
For example, from the repository root, with a configured AArch64 Linux
sysroot, clang, LLD, LLVM utilities, Lean and qemu-aarch64-static:

```sh
dir=benchmarks/equivalence/a64/cmsis
cargo build --locked --release -p nocompiler-rel
bash "$dir/build.sh" "$CMSIS_DSP" "$CMSIS_CORE_INCLUDE" "$SYSROOT" "$WORK/objects"
python3 "$dir/run.py" target/release/nocompiler-rel "$WORK/objects" "$SYSROOT" "$WORK/fixed.jsonl" --eps 1e-6
python3 -B "$dir/table.py" "$WORK/fixed.jsonl" --eps 1e-6 \
    --reference-dir "$WORK/objects" --replay-with target/release/nocompiler-rel
python3 -B "$dir/test_reporting.py"
```

Pass function names after the output file or set `CANDS=ref,fma` to select
a subset. The default covers 10 functions and 9 variants. Set `CC_AARCH64`
to a clang wrapper if the harness needs additional sysroot search paths.
The build compiles each variant once. The runner links the two renamed
objects into a static test ELF and proves the same `ref` and `cand` symbols
that QEMU executes. The JSONL records its SHA-256 and both function hashes.
This binds the experiment to the linked harness. It does not prove correctness
of arbitrary subsequent links.

- All lane attempts use the same `--eps`. A separate `--explore-bound` run
  adds the diagnostic bound search and is excluded from fixed-accuracy results.
  Run it with a different output path. The inferred bound is a search result.
  Only the supplied tolerance is checked in the final theorem.
- The audited `RelCheck.bound_approx` theorem connects the parsed ELF bytes
  to executable code under the loader hypotheses. Both report hashes must
  match the file used by QEMU. This remains a partial function theorem.
- Each row retains every command, exit code, report and available assumption.
  The table counts a variant only when distinct code passes a fixed-tolerance
  proof and differential test. Self-comparisons, identical code, failed tests,
  missing files and inconclusive proofs remain visible. No count measures speed.
  The table groups counts by trip limit, required multiple and tolerance.
  Older records without a domain appear in a separate group. Check the
  per-row assumptions for further restrictions.
- The test uses 2,000 trials, bounded inputs and disjoint buffers. Unroll and
  NEON cases use multiples of four. Single-input statistics use positive lengths.
  Either side producing NaN or infinity fails the test. Positive and negative
  zeros agree numerically and sign differences are counted. A nonzero result
  against a zero reference makes the relative maximum undefined. Every nonzero
  reference, including subnormals, uses its actual magnitude as denominator.
- Times in seconds overlap. Total time includes linking, QEMU and all attempts.
  Failed time sums unsuccessful attempts. Inference and Lean proof time sum
  the CLI phase reports when available. The final successful attempt includes
  both phases. Bound run time measures entire exploratory attempts because
  the CLI does not isolate the bound search. Missing phase times are unknown.
- The [historical table](results.md) used a different protocol and cannot
  establish a fixed-tolerance success rate.

Keep the output directory next to the JSONL and run the table command from
the same working directory. Each pair retains its ELF, fixed contract and
audited Lean module. The table reconstructs the expected command and domain,
checks both symbol hashes, the ELF, contract and proof digests, the effective
specification, recorded axioms and measured absolute error. Missing or
inconsistent evidence cannot count as a pass.

For an independent check, keep the reference objects and checker outside
the candidate editor's writable workspace. Set the tolerance in the job
that runs the table. The table compares the linked reference symbol with
the matching `arm_*_f32` symbol in that trusted object, regenerates the
contract and replays the proof in a fresh directory. It requires a positive
trip witness, the same theorem, assumptions, effective specification and
axioms. A relocated reference whose instruction bytes differ is excluded.
Without the three replay arguments the table reports consistency only.
The table never executes commands from the JSONL or runs the candidate.
The differential measurements still require a trusted QEMU run.
Performance is unmeasured and deployment remains unverified for every row.
