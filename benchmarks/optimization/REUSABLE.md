# Reusable patched libraries

The Thumb archives below are produced by `build_thumb_archives.sh WORK_DIR OUT_DIR`.
The script records the SHA-256, archive member, function, linked region start, object
file offset and scope in one JSON manifest per archive. `nocompiler archive-check`
checks the original and patched bytes against the L2-verified firmware regions,
checks that no relocation writes within a replacement, and checks that all other
archive bytes agree. The table records this tool-checked correspondence and the
scope of the linked L2 proofs.

| Archive | Regions | Patched SHA-256 |
| --- | ---: | --- |
| `libcmsis-nn-patched.a` | 15 | `4085f9f798f10af1ad0409fae464b1fd4f578d5124c1ee2c09b374a89ec40b60` |
| `libcmsis-dsp-patched.a` | 17 | `a446303c43a3b89936a696d2ba2c98f99bc1fa315daac0782416c3fb5617bae2` |
| `libtflm-signal-patched.a` | 13 | `a41b668f50c5b5dd3fd72b1131527a2db15ab93a2f3909271c4dec489f9acaef` |

The AArch64 shared libraries have linked ET_DYN in-place L2 proofs.

| Shared library | Proved regions | Patched SHA-256 |
| --- | ---: | --- |
| `libcmsis-nn-patched.so` | 3 | `4782162f497cc25d3f4fbc353ba4b8fcba5f60b6ed522f1ac3a7ef94e3a9a7a3` |
| `libtflm-reference-patched.so` | 3 | `b73ac1d5b6f22c8b56cc3e5e25f51d5c3544d58a65261424e56c6b31f6f68ed8` |

## Thumb patch regions

The offsets below are relative to the start of the named `.o` member.

### cmsis-nn

| Function | Member | Object file offset | Bytes | Scope |
| --- | --- | ---: | ---: | --- |
| `arm_elementwise_add_s8` | `arm_elementwise_add_s8.o` | `0xf2` | 70 | region |
| `arm_elementwise_mul_s8` | `arm_elementwise_mul_s8.o` | `0xaa` | 44 | region |
| `arm_s8_to_s16_unordered_with_offset` | `arm_s8_to_s16_unordered_with_offset.o` | `0x38` | 120 | whole-function |
| `arm_nn_mat_mult_kernel_s8_s16` | `arm_nn_mat_mult_kernel_s8_s16.o` | `0x270` | 94 | region |
| `arm_nn_vec_mat_mult_t_s8` | `arm_nn_vec_mat_mult_t_s8.o` | `0x1c0` | 56 | region |
| `arm_nn_vec_mat_mult_t_s8` | `arm_nn_vec_mat_mult_t_s8.o` | `0x4c0` | 56 | region |
| `arm_nn_vec_mat_mult_t_s4` | `arm_nn_vec_mat_mult_t_s4.o` | `0x1b0` | 112 | region |
| `arm_nn_vec_mat_mult_t_s4` | `arm_nn_vec_mat_mult_t_s4.o` | `0x378` | 112 | region |
| `arm_nn_mat_mult_kernel_row_offset_s8_s16` | `arm_nn_mat_mult_kernel_row_offset_s8_s16.o` | `0x258` | 88 | region |
| `arm_avgpool_s8` | `arm_avgpool_s8.o` | `0x256` | 10 | region |
| `arm_avgpool_s8` | `arm_avgpool_s8.o` | `0x294` | 6 | region |
| `arm_depthwise_conv_s8_opt` | `arm_depthwise_conv_s8_opt.o` | `0x4d0` | 128 | region |
| `arm_nn_softmax_common_s8` | `arm_nn_softmax_common_s8.o` | `0xc8` | 50 | region |
| `arm_nn_mat_mult_kernel_s4_s16` | `arm_nn_mat_mult_kernel_s4_s16.o` | `0x36a` | 52 | region |
| `arm_max_pool_s8` | `arm_max_pool_s8.o` | `0xb06` | 10 | region |

### cmsis-dsp

| Function | Member | Object file offset | Bytes | Scope |
| --- | --- | ---: | ---: | --- |
| `arm_dot_prod_q15` | `arm_dot_prod_q15.o` | `0x38` | 108 | whole-function |
| `arm_power_q15` | `arm_power_q15.o` | `0x38` | 104 | whole-function |
| `arm_fir_q15` | `arm_fir_q15.o` | `0x2e0` | 48 | region |
| `arm_fir_q15` | `arm_fir_q15.o` | `0x400` | 46 | region |
| `arm_biquad_cascade_df1_q15` | `arm_biquad_cascade_df1_q15.o` | `0xa0` | 94 | region |
| `arm_mat_mult_q15` | `arm_mat_mult_q15.o` | `0xd0` | 34 | region |
| `arm_conv_q15` | `arm_conv_q15.o` | `0x1b8` | 34 | region |
| `arm_correlate_q15` | `arm_correlate_q15.o` | `0x248` | 104 | region |
| `arm_fir_decimate_q15` | `arm_fir_decimate_q15.o` | `0x180` | 58 | region |
| `arm_biquad_cascade_df1_q31` | `arm_biquad_cascade_df1_q31.o` | `0xd0` | 196 | region |
| `arm_rms_q15` | `arm_rms_q15.o` | `0x50` | 24 | region |
| `arm_mult_q15` | `arm_mult_q15.o` | `0x6a` | 22 | region |
| `arm_rfft_q15` | `arm_rfft_q15.o` | `0xd4` | 118 | region |
| `arm_fir_interpolate_q15` | `arm_fir_interpolate_q15.o` | `0x1a8` | 16 | region |
| `arm_cfft_radix4by2_q15` | `arm_cfft_q15.o` | `0x348` | 168 | region |
| `arm_cfft_radix4by2_inverse_q15` | `arm_cfft_q15.o` | `0x180` | 168 | region |
| `arm_fir_q31` | `arm_fir_q31.o` | `0x386` | 60 | region |

### tflm-signal

| Function | Member | Object file offset | Bytes | Scope |
| --- | --- | ---: | ---: | --- |
| `tflm_signal::ApplyWindow` | `window.o` | `0x70` | 28 | region |
| `kf_work` | `kiss_fft.o` | `0x854` | 40 | region |
| `kf_work` | `kiss_fft.o` | `0x8be` | 78 | region |
| `kf_work` | `kiss_fft.o` | `0x1332` | 94 | region |
| `tflite::tflm_signal::SpectrumToEnergy` | `energy.o` | `0x152` | 32 | region |
| `tflite::tflm_signal::Sqrt32` | `square_root_32.o` | `0x88` | 84 | region |
| `tflite::tflm_signal::FilterbankSqrt` | `filter_bank_square_root.o` | `0x50` | 6 | region |
| `tflite::tflm_signal::FftAutoScale` | `fft_auto_scale.o` | `0x84` | 16 | region |
| `tflite::tflm_signal::FilterbankSpectralSubtraction` | `filter_bank_spectral_subtraction.o` | `0x80` | 50 | region |
| `tflite::tflm_signal::MaxAbs16` | `max_abs.o` | `0xa8` | 14 | region |
| `tflite::tflm_signal::ApplyPcanAutoGainControlFixed` | `pcan_argc_fixed.o` | `0x14a` | 36 | region |
| `tflite::tflm_signal::FilterbankAccumulateChannels` | `filter_bank.o` | `0x134` | 90 | region |
| `tflite::tflm_signal::Log32` | `log.o` | `0x70` | 58 | region |

## Relocatable object commands

The object commands accept little-endian RV64/RVC, AArch64, and Thumb-mode ARM32
ELF objects. Select a function with `file.o:function`, `lib.a:member.o:function`,
or `lib.a:function` when the archive contains one definition.

```sh
nocompiler equiv object inspect libfoo.a:foo
nocompiler equiv prove orig.o:foo opt.o:foo --in-place
nocompiler equiv prove libfoo.a:foo opt.s:foo --in-place --patched libfoo-patched.a
```

Use `--object-offset` and `--object-size` to select a byte range within the
function. The output preserves all bytes outside the region. The proof binds the
replacement to the ELF section and quantifies over section placements and the
contents of relocation fields outside the region. The semantic proofs cover
identical regions, the RV64/RVC and AArch64 discarded-result instructions in the
test fixtures, and the Thumb FilterbankSqrt paired-load replacement. The object
proof currently rejects other replacement patterns, relocation writes inside the
region, and RISC-V relaxation.

`equiv object patch` provides a structural checker and writer with the same
file-preservation rule. It reports `tool-checked`. `archive-check --emit-binding`
exports the byte-binding theorems for the Thumb manifests.
