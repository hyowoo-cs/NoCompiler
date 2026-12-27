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
