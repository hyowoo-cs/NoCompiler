# Fast-CDR and TFLM on native AArch64

Measured 2026-12-27 on Qualcomm CPU part 0x001, Ubuntu 24.04 under WSL2.
Each cell is the median of five process medians. Within each process the
runner warms both versions, alternates AB/BA for 20 pairs, and reports the
median of original time divided by patched time and the interquartile range.
It uses CLOCK_MONOTONIC_RAW and doubles the batch until the baseline takes
at least 3 ms. CPU 4 is the default. Set CPU to change affinity.
These are repeated calls on reused buffers. Application speedup depends on
the fraction of runtime spent in each path.

## Fast-CDR

The Jazzy repository offered 2.2.9. The four existing replacements apply at
new addresses. Separate glibc namespaces load the original and modified
libraries with the same C++ wrapper. Each timed call constructs a FastBuffer
and Cdr over caller-owned storage, calls serialize_array or deserialize_array,
checks the cursor length, and destroys the objects. Before timing, the runner
checks wire bytes, decoded values, length and trailing guards for lengths
0 through 999 in both byte orders and at each timed length.

| Elements | Serialize i16 | Deserialize i16 | Serialize i32 | Deserialize i32 |
| --- | ---: | ---: | ---: | ---: |
| 16 BE | 1.459× | 2.030× | 3.424× | 3.433× |
| 1024 BE | 1.999× | 1.759× | 3.762× | 3.991× |
| 65536 BE | 2.029× | 1.756× | 3.801× | 4.000× |
| 1024 LE | 1.013× | 0.992× | 1.000× | 0.984× |

Only the big-endian path swaps bytes on this host. At 1024 elements the
i32 BE process medians ranged from 3.716× to 4.558× for writes and 3.670×
to 4.108× for reads. The LE control showed no consistent improvement.

## TFLM

The tested wrappers use int8 reference kernels. Add lengths are 256, 4096
and 65536. Depthwise uses 16×16 images, 3×3 filters and 4, 16 or 64 channels.
Conv uses 8×8 images, 1×1 filters, eight output channels and 16, 64 or 128
input channels. The runner checks 4000 generated cases each for Add and
Depthwise and all input depths 1–128 for experimental Conv against the
unmodified library. It also checks the timed fixtures.

| Candidate | Small | Medium | Large | Evidence |
| --- | ---: | ---: | ---: | --- |
| Add schedule | 1.019× | 1.012× | 1.013× | L2 region |
| Depthwise keep spill | 0.999× | 0.997× | 1.007× | L2 region |
| Add RDM | 2.015× | 2.049× | 1.953× | Experimental |
| Depthwise index | 1.014× | 1.022× | 0.990× | Experimental |
| Conv dot | 1.085× | 1.322× | 1.566× | Experimental |

The two schedule changes have little effect on whole calls. The experimental
Add speedup held across sizes (all process medians 1.928–2.128×). Keep
experimental candidates separate. Arithmetic.lean proves the Q31 rounding
identity, saturation under a product bound, second rounding for positive
right shifts, and the four-term dot product identity over integers. It does
not certify instruction semantics, lane reduction, control flow or memory
accesses of these experimental kernels.

## Add with vector SQRDMULH

The optional `--rdm` run replaces only Add. It uses the two-lane instruction
because the Lean decoder supports that encoding. FMOV reads only lane zero.
Over five processes the median paired speedups were **2.026×**, **2.014×**
and **1.991×** at 256, 4096 and 65536 elements. The unmodified Depthwise
measurements serve as a control.

### Function equivalence and trust boundary

The `--rdm` run checks the complete `baseline_add` call from entry through
RET before timing it. The original scalar candidate remains available via
`--experimental`. The proof applies only to the vector candidate.

[check-rdm.sh](../tflm/aarch64-reference/check-rdm.sh) ties the proof to
the two ELF digests. It also compares the 27 words of the three multiply
and rounding sequences with [Rdm.lean](../tflm/aarch64-reference/Rdm.lean).
Those local lemmas directly use the repository's Arm64 decoder and execution
semantics. The whole-function result uses a separate proof route.

1. [function.py](../tflm/aarch64-reference/function.py) disassembles the
   pinned functions with Capstone. A specialized symbolic interpreter walks
   both successors of every conditional branch. It checks memory events,
   the product operands, the two overflow tails, the entry and return paths
   and the loop invariant with Z3. Every decoded instruction before the
   candidate padding must be visited. Unsupported paths and unknown solver
   results fail the run.
2. At iteration `i`, the original holds the index in X6. The candidate holds
   the remaining count in W0 and three pointers advanced by `i`. Both read
   the two current bytes before storing the same output byte. The remaining
   count decreases strictly and both return after the last store. Signed
   nonpositive sizes return immediately. The stack save and restore are
   checked separately from the shared byte memory.
3. [emit_add.py](../tflm/aarch64-reference/emit_add.py) writes the lifted
   expressions and theorem to `Lifted.lean` beside the benchmark images.
   [Function.lean](../tflm/aarch64-reference/Function.lean) proves the
   signed product bounds and stability of the original parameter reads.
   Lean proves `Tflm.Add.baseline_add` by induction for every signed 32-bit
   count and every initial byte memory satisfying the contract, including
   overlapping inputs and output. The conclusion is equality of the entire
   shared memory. The checker prints the theorem's axioms, including native
   `bv_decide` evaluation.

The contract is a void Linux AArch64 call with valid code and ordinary
readable inputs, writable output, and a private aligned 16-byte stack frame
below entry SP. Buffers must stay within valid storage. No concurrent mutation,
memory-mapped I/O or writes to code are modeled. For positive lengths the
three shifts at parameter offsets 20, 32 and 40 must be in [-31, 0], and
the output must be separate from the first 52 bytes of the parameter object.
The observed state includes the return target, SP, preserved registers and
memory outside the private frame. Caller-saved registers, NZCV and FPSR.QC
are unobserved. The candidate can set QC on saturation. Applications that
observe that flag need a stronger contract.

This is a mixed SMT and Lean proof. It trusts Capstone, the specialized
Python instruction semantics and translation, Z3 and Lean's native evaluation.
The link from all ELF instructions to the lifted functions has no independent
Lean refinement proof. This route does not emit a NoCompiler L2 certificate.

## Replay

From benchmarks/optimization on Linux AArch64 with glibc, g++, Clang,
LLVM utilities, Python 3, curl, dpkg-deb and the release nocompiler binary.
Use dedicated output directories. Proof runs rebuild the candidate.
The script checks the original ELF hash before applying fixed offsets.

```bash
set -eu
d=$(mktemp -d)
pkg=ros-jazzy-fastcdr_2.2.9-1noble.20261212.143332_arm64.deb
curl -fsSL "http://packages.ros.org/ros2/ubuntu/pool/main/r/ros-jazzy-fastcdr/$pkg" -o "$d/fast.deb"
echo "9c109c8ea2d8cefd09939099615301485840cd05e28a707b0f44e6d37c2dce90  $d/fast.deb" | sha256sum -c -
dpkg-deb -x "$d/fast.deb" "$d/ros"
native/arrays.sh fastcdr "$d/ros/opt/ros/jazzy" "$d/f" --prove
native/arrays.sh fastcdr "$d/ros/opt/ros/jazzy" "$d/f"

mkdir "$d/src" "$d/arm"
rev=dfa2fe57c3cb6bb3460dac5e3d001176349ae8f1
curl -fsSL "https://codeload.github.com/tensorflow/tflite-micro/tar.gz/$rev" | tar xz --strip-components=1 -C "$d/src"
curl -fsSL https://developer.arm.com/-/media/Files/downloads/gnu/15.2.rel1/binrel/arm-gnu-toolchain-15.2.rel1-aarch64-aarch64-none-elf.tar.xz -o "$d/arm.tar.xz"
echo "46195685b6aec1077e3f1b7706b43a6aa1fef4d8d3bff3a411b7dad1c5b1196b  $d/arm.tar.xz" | sha256sum -c -
tar xf "$d/arm.tar.xz" --strip-components=1 -C "$d/arm"
export CXX="$d/arm/bin/aarch64-none-elf-g++"
# This build used LLD 22.1.2 from Rust's gcc-ld directory.
rustup toolchain install 1.95.0 --profile minimal
export PATH="$(rustc +1.95.0 --print sysroot)/lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld:$PATH"
native/arrays.sh tflm "$d/src" "$d/t" --prove
native/arrays.sh tflm "$d/src" "$d/t"
native/arrays.sh tflm "$d/src" "$d/ex" --experimental
(cd ../../lean && lake build Arm64.Trusted.ISA.Decode Arm64.Trusted.ISA.Eval)
python3 -m venv "$d/proof-env"
export RDM_PYTHON="$d/proof-env/bin/python"
"$RDM_PYTHON" -m pip install capstone==5.0.9 z3-solver==5.5.0.0
native/arrays.sh tflm "$d/src" "$d/rdm" --rdm
# Negative controls mutate decoded instructions after the ELF hash check.
"$RDM_PYTHON" -B tflm/aarch64-reference/mutations.py "$d/rdm/reference.so" "$d/rdm/patched.so"
(cd ../../lean && lean ../benchmarks/optimization/tflm/aarch64-reference/Arithmetic.lean)
```

Both combined L2 runs returned `region-proved` with exit 0 and an in-place
check outside the specified ranges. The Fast-CDR certificates carry the
original cursor and buffer separation or bounds requirements. Three regions
cover a loop step and the i16 deserializer includes a loop invariant.
The TFLM rebuild differs in hash from the earlier reference README. Proofs
were replayed on the measured images. The results assume executable code
at link-time addresses and the supplied entry and live-out contracts.
They leave SIMD observations unconstrained and do not establish whole-library
equivalence or performance.

| Patched image | SHA-256 |
| --- | --- |
| Fast-CDR | `e8c8855e8f565e51de2003635510c41a110559a945b89a15b25defad899e36af` |
| TFLM schedules | `5da0fc966d1d71f75ce644d7eccb3bc85129766059a8100a393545c749803d64` |
| TFLM experimental | `6d6772b1fb18bb65ca381ef23d9f29cacf2db9eed8025793ff33233a738c087f` |
| TFLM vector Add | `a0af7f023ea2d75273393410b04b9698eac912e9f2f8c61b60c7961dceb233a2` |
