#include "paired.h"
#include "tensorflow/lite/micro/kernels/internal/types.h"
#include <random>

using tflite::RuntimeShape;
using tflite::micro::ArithmeticParams;
using tflite::micro::DepthwiseParams;
using Add = void (*)(int, const ArithmeticParams&, const int8_t*, const int8_t*, int8_t*);
template<class Params> using Convolution = void (*)(const Params&, const int32_t*, const int32_t*,
                       const RuntimeShape&, const int8_t*, const RuntimeShape&, const int8_t*,
                       const RuntimeShape&, const int32_t*, const RuntimeShape&, int8_t*);

int main(int argc, char** argv) {
    Add add[2];
    using Depth = Convolution<DepthwiseParams>;
    using Conv = Convolution<tflite::micro::ConvParams>;
    Depth depth[2];
    Conv regular[2];
    for (int v : {0, 1}) {
        auto lib = load(argv[v+1]);
        add[v] = symbol<Add>(lib, "baseline_add");
        regular[v] = symbol<Conv>(lib, "baseline_conv");
        depth[v] = symbol<Depth>(lib, "baseline_depthwise");
    }
    std::mt19937 rng(12345);
    std::vector<int8_t> x(65536), y(65536), out(65537);
    auto test = [&](int n, auto call) {
        std::fill(out.begin(), out.end(), 42);
        call(0);
        auto ref = out;
        std::fill_n(out.begin(), n, -42);
        call(1);
        require(ref == out && out[n] == 42, "output or guard mismatch");
    };
    for (int i = 0; i < 4003; ++i) {
        bool timed = i >= 4000;
        int n = timed ? 256 << (4*(i-4000)) : i % 261;
        int side = timed ? 16 : 5;
        int channels = timed ? 4 << (2*(i-4000)) : 1+i%48;
        int k = timed ? 3 : 1 + 2*(i%2);
        int pixels = side*side*channels;
        for (int j = 0; j < std::max(n, pixels); ++j) {
            x[j] = int8_t(rng());
            y[j] = int8_t(rng());
        }
        ArithmeticParams a{};
        a.input1_offset = int8_t(rng());
        a.input2_offset = int8_t(rng());
        a.output_offset = int8_t(rng());
        a.left_shift = 20;
        // Preserve the timing fixtures. Exercise both signs and Q31 rounding
        // boundaries independently in the three scales of the differential cases.
        constexpr int32_t multipliers[] = {
            INT32_MIN, INT32_MAX, -(1<<30), -1, 0, 1, (1<<30)-1, 1<<30, (1<<30)+1
        };
        auto multiplier = [&](int index) {
            return timed ? 1<<30 : multipliers[index % 9];
        };
        a.input1_multiplier = multiplier(i);
        a.input2_multiplier = multiplier(i / 9);
        a.output_multiplier = multiplier(i / 81);
        a.input1_shift = timed ? -1 : -int(rng()%32);
        a.input2_shift = timed ? -2 : -int(rng()%32);
        a.output_shift = timed ? -17 : -int(rng()%32);
        a.quantized_activation_min = -128;
        a.quantized_activation_max = 127;
        auto sum = [&](int v) { add[v](n, a, x.data(), y.data(), out.data()); };
        test(n, sum);
        if (timed) measure("add", n, sum);

        int dims[] = {1, side, side, channels}, weights[] = {1, k, k, channels};
        RuntimeShape shape(4, dims), filter(4, weights), bias(1, &channels);
        DepthwiseParams d{};
        d.depth_multiplier = 1;
        d.stride_width = d.stride_height = 1;
        d.dilation_width_factor = d.dilation_height_factor = 1;
        d.padding_values.width = d.padding_values.height = k/2;
        d.quantized_activation_min = -128;
        d.quantized_activation_max = 127;
        d.input_offset = int8_t(rng());
        std::vector<int32_t> mul(channels), shift(channels), b(channels);
        for (int j = 0; j < channels; ++j) {
            mul[j] = rng() >> 1;
            shift[j] = -int(rng()%10);
            b[j] = int16_t(rng());
        }
        auto conv = [&](int v) {
            depth[v](d, mul.data(), shift.data(), shape, x.data(), filter, y.data(),
                     bias, b.data(), shape, out.data());
        };
        test(pixels, conv);
        if (timed) measure("depthwise channels", channels, conv);
    }
    if (argc == 4) {
        // The optional dot product patch handles chunks of 16 input channels.
        tflite::micro::ConvParams p{};
        p.stride_width = p.stride_height = 1;
        p.dilation_width_factor = p.dilation_height_factor = 1;
        p.quantized_activation_min = -128;
        p.quantized_activation_max = 127;
        p.input_offset = -37;
        int od = 8, dims[] = {1, 8, 8, od};
        RuntimeShape output(4, dims), bias(1, &od);
        std::vector<int32_t> mul(od, 1<<30), shift(od, -10), b(od, 123);
        for (int id = 1; id <= 128; ++id) {
            int in[] = {1, 8, 8, id}, weights[] = {od, 1, 1, id};
            RuntimeShape input(4, in), filter(4, weights);
            auto call = [&](int v) {
                regular[v](p, mul.data(), shift.data(), input, x.data(), filter, y.data(),
                           bias, b.data(), output, out.data());
            };
            test(64*od, call);
            if (id == 16 || id == 64 || id == 128) measure("conv channels", id, call);
        }
    }
}
