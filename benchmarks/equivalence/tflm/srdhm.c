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
 * tflite::micro::SaturatingRoundingDoublingHighMul<int32_t>.
 */
#include <stdint.h>

__attribute__((noinline))
int32_t SaturatingRoundingDoublingHighMul(int32_t a, int32_t b) {
  int overflow = a == b && a == INT32_MIN;
  int64_t ab_64 = (int64_t)a * (int64_t)b;
  int32_t nudge = ab_64 >= 0 ? (1 << 30) : (1 - (1 << 30));
  int32_t ab_x2_high32 = (int32_t)((ab_64 + nudge) / (1ll << 31));
  return overflow ? INT32_MAX : ab_x2_high32;
}
