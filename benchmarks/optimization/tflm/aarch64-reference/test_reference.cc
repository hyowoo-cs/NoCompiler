#include "tensorflow/lite/micro/kernels/internal/types.h"

using tflite::RuntimeShape;
using tflite::micro::ArithmeticParams;
using tflite::micro::ConvParams;
using tflite::micro::DepthwiseParams;

extern "C" void* memcpy(void* out, const void* in, size_t size) {
    auto* dst = static_cast<unsigned char*>(out);
    const auto* src = static_cast<const unsigned char*>(in);
    for (size_t i = 0; i < size; ++i) dst[i] = src[i];
    return out;
}

extern "C" {
void add_o(int, const ArithmeticParams&, const int8_t*, const int8_t*, int8_t*);
void add_c(int, const ArithmeticParams&, const int8_t*, const int8_t*, int8_t*);
#define DECLARE_CONV(name, params)     void name(const params&, const int32_t*, const int32_t*, const RuntimeShape&,               const int8_t*, const RuntimeShape&, const int8_t*, const RuntimeShape&,               const int32_t*, const RuntimeShape&, int8_t*)
DECLARE_CONV(conv_o, ConvParams);
DECLARE_CONV(conv_c, ConvParams);
DECLARE_CONV(depthwise_o, DepthwiseParams);
DECLARE_CONV(depthwise_c, DepthwiseParams);
}

static uint32_t seed = 12345;
static uint32_t next() {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

constexpr int kInputDepth = 48;
constexpr int kOutputDepth = 96;
constexpr int kInputCapacity = 2 * 5 * 5 * kInputDepth;
constexpr int kOutputCapacity = 2 * 5 * 5 * kOutputDepth;
static int8_t input[kInputCapacity], filter[3 * 3 * kInputDepth * 5];
static int8_t original[kOutputCapacity], candidate[kOutputCapacity];
static int32_t multiplier[kOutputDepth], shift[kOutputDepth], bias[kOutputDepth];

template <typename Params, typename Op>
bool check_conv(Params& params, Op orig, Op cand, bool depthwise, unsigned trial) {
    int id = 1 + trial % kInputDepth;
    int od = depthwise ? id * (1 + trial % 2) : 1 + trial % 5;
    int batch = 1 + trial / 2 % 2;
    int filter_size = 1 + next() % 3;
    int stride = 1 + next() % 2;
    int dilation = 1 + next() % 2;
    int pad = dilation * (filter_size - 1) / 2;
    int output_size = (5 + 2 * pad - dilation * (filter_size - 1) - 1) / stride + 1;
    int32_t input_dims[4] = {batch, 5, 5, id};
    int32_t filter_dims[4] = {depthwise ? 1 : od, filter_size, filter_size, depthwise ? od : id};
    int32_t output_dims[4] = {batch, output_size, output_size, od};
    RuntimeShape input_shape(4, input_dims), filter_shape(4, filter_dims), output_shape(4, output_dims);
    RuntimeShape bias_shape(1, &od);
    params.stride_width = params.stride_height = stride;
    params.dilation_width_factor = params.dilation_height_factor = dilation;
    params.padding_values.width = params.padding_values.height = pad;
    params.input_offset = (int8_t)next();
    params.output_offset = (int8_t)next();
    params.quantized_activation_min = -1 - (next() % 128);
    params.quantized_activation_max = next() % 128;

    for (int i = 0; i < batch * 25 * id; ++i)
        input[i] = (int8_t)next();
    for (int i = 0; i < filter_dims[0] * filter_dims[3] * filter_size * filter_size; ++i)
        filter[i] = (int8_t)next();
    for (int i = 0; i < od; ++i) {
        multiplier[i] = next() >> 1;
        shift[i] = -(int)(next() % 31);
        bias[i] = (int16_t)next();
    }
    for (int i = 0; i < kOutputCapacity; ++i)
        original[i] = candidate[i] = 0x5a;
    const int32_t* bias_input = (trial & 1) ? bias : nullptr;
    orig(params, multiplier, shift, input_shape, input, filter_shape, filter, bias_shape, bias_input,
         output_shape, original);
    cand(params, multiplier, shift, input_shape, input, filter_shape, filter, bias_shape, bias_input,
         output_shape, candidate);
    for (int i = 0; i < kOutputCapacity; ++i)
        if (original[i] != candidate[i]) return false;
    return true;
}

extern "C" void _start() {
    long result = 0;
    for (unsigned trial = 0; trial < 4000; ++trial) {
        ArithmeticParams add{};
        add.input1_offset = (int8_t)next();
        add.input2_offset = (int8_t)next();
        add.output_offset = (int8_t)next();
        add.left_shift = next() % 23;
        add.input1_multiplier = next() >> 1;
        add.input2_multiplier = next() >> 1;
        add.output_multiplier = next() >> 1;
        add.input1_shift = -(int)(next() % 32);
        add.input2_shift = -(int)(next() % 32);
        add.output_shift = -(int)(next() % 32);
        add.quantized_activation_min = -1 - (next() % 128);
        add.quantized_activation_max = next() % 128;
        int n = trial % 261;
        for (int i = 0; i <= n; ++i) {
            input[i] = (int8_t)next();
            filter[i] = (int8_t)next();
            original[i] = candidate[i] = 0x5a;
        }
        add_o(n, add, input, filter, original);
        add_c(n, add, input, filter, candidate);
        for (int i = 0; i <= n; ++i)
            if (original[i] != candidate[i]) result = 1;
        ConvParams conv{};
        if (!check_conv(conv, conv_o, conv_c, false, trial)) result |= 2;
        DepthwiseParams depthwise{};
        depthwise.depth_multiplier = 1 + trial % 2;
        if (!check_conv(depthwise, depthwise_o, depthwise_c, true, trial)) result |= 4;
        if (result) break;
    }
    register long status __asm__("x0") = result;
    register long syscall __asm__("x8") = 93;
    __asm__ volatile("svc 0" : : "r"(status), "r"(syscall) : "memory");
    __builtin_unreachable();
}
