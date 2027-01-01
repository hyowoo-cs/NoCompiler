/* Copyright 2026 The TensorFlow Authors. All Rights Reserved.
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */
/*
 * TFLite Micro commit 57bd10c0305c00b8d2a7df3d6c84bb6bf5fd5703
 * tensorflow/lite/micro/kernels/internal/fixedpoint.h
 * tflite::micro::exp_on_interval_between_negative_one_quarter_and_0_excl<int32_t>
 * and the int32_t helpers it uses, on raw Q0.31 values.
 */
#include <stdint.h>

static inline int32_t WrappingAdd(int32_t a, int32_t b) {
  return (int32_t)((uint32_t)a + (uint32_t)b);
}

static inline int32_t SaturatingRoundingDoublingHighMul(int32_t a, int32_t b) {
  int overflow = a == b && a == INT32_MIN;
  int64_t ab_64 = (int64_t)a * (int64_t)b;
  int32_t nudge = ab_64 >= 0 ? (1 << 30) : (1 - (1 << 30));
  int32_t ab_x2_high32 = (int32_t)((ab_64 + nudge) / (1ll << 31));
  return overflow ? INT32_MAX : ab_x2_high32;
}

static inline int32_t RoundingDivideByPOT(int32_t x, int exponent) {
  int32_t mask = (int32_t)((1ll << exponent) - 1);
  int32_t remainder = x & mask;
  int32_t threshold = (mask >> 1) + (x < 0 ? 1 : 0);
  return WrappingAdd(x >> exponent, remainder > threshold ? 1 : 0);
}

__attribute__((noinline))
int32_t exp_on_interval_between_negative_one_quarter_and_0_excl(int32_t a) {
  const int32_t constant_term = 1895147668;     /* exp(-1/8) */
  const int32_t constant_1_over_3 = 715827883;  /* 1/3 */
  int32_t x = WrappingAdd(a, 1 << 28);          /* a + 1/8 */
  int32_t x2 = SaturatingRoundingDoublingHighMul(x, x);
  int32_t x3 = SaturatingRoundingDoublingHighMul(x2, x);
  int32_t x4 = SaturatingRoundingDoublingHighMul(x2, x2);
  int32_t x4_over_4 = RoundingDivideByPOT(x4, 2);
  int32_t x4_over_24_plus_x3_over_6_plus_x2_over_2 = RoundingDivideByPOT(
      WrappingAdd(SaturatingRoundingDoublingHighMul(
                      WrappingAdd(x4_over_4, x3), constant_1_over_3),
                  x2),
      1);
  return WrappingAdd(
      constant_term,
      SaturatingRoundingDoublingHighMul(
          constant_term,
          WrappingAdd(x, x4_over_24_plus_x3_over_6_plus_x2_over_2)));
}
