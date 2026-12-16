#include "tensorflow/lite/micro/kernels/internal/reference/integer_ops/add.h"
#include "tensorflow/lite/micro/kernels/internal/reference/integer_ops/conv.h"
#include "tensorflow/lite/micro/kernels/internal/reference/integer_ops/depthwise_conv.h"

using tflite::RuntimeShape;

extern "C" void baseline_add(int size, const tflite::ArithmeticParams& params,
                             const int8_t* a, const int8_t* b, int8_t* out) {
  tflite::micro::reference_integer_ops::AddElementwise(size, params, a, b, out);
}

extern "C" void baseline_conv(const tflite::ConvParams& params, const int32_t* multiplier,
    const int32_t* shift, const RuntimeShape& input_shape, const int8_t* input,
    const RuntimeShape& filter_shape, const int8_t* filter, const RuntimeShape& bias_shape,
    const int32_t* bias, const RuntimeShape& output_shape, int8_t* output) {
  tflite::micro::reference_integer_ops::ConvPerChannel(params, multiplier, shift, input_shape, input,
      filter_shape, filter, bias_shape, bias, output_shape, output);
}

extern "C" void baseline_depthwise(const tflite::DepthwiseParams& params, const int32_t* multiplier,
    const int32_t* shift, const RuntimeShape& input_shape, const int8_t* input,
    const RuntimeShape& filter_shape, const int8_t* filter, const RuntimeShape& bias_shape,
    const int32_t* bias, const RuntimeShape& output_shape, int8_t* output) {
  tflite::micro::reference_integer_ops::DepthwiseConvPerChannel(params, multiplier, shift, input_shape,
      input, filter_shape, filter, bias_shape, bias, output_shape, output);
}
