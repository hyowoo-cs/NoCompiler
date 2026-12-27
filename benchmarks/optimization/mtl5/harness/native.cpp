// Time the exact exported entry points in the original and deployed ELFs.
// measure.c runs the boundary, guard and callee-saved register tests first.
#include "../../native/paired.h"
#include <cstdint>
#include <cstring>
#include <random>

template<class T> static void fill(T* p, size_t n, unsigned seed) {
    std::mt19937 rng(seed);
    for (size_t i = 0; i < n; ++i) p[i] = static_cast<T>(int(rng() % 17) - 8);
}

template<class T, class Acc>
static void rows(void* libs[2], const char* name, int k, bool gemv) {
    using Fn = void (*)(const T*, const T*, Acc*);
    Fn f[] = {symbol<Fn>(libs[0], name), symbol<Fn>(libs[1], name)};
    constexpr int n = 128;
    std::vector<T> a(n*k), b(n*k), panel(8*k);
    std::vector<Acc> c[2] = {std::vector<Acc>(n*n), std::vector<Acc>(n*n)};
    fill(a.data(), a.size(), 587);
    fill(b.data(), b.size(), 588);
    auto kernel = [&](int j) { f[j](a.data(), b.data(), c[j].data()); };
    kernel(0);
    kernel(1);
    require(std::memcmp(c[0].data(), c[1].data(), 8*sizeof(Acc)) == 0, "kernel mismatch");
    measure("kernel K", k, kernel);

    // Include the common packing and outer loops for a complete driver call.
    auto driver = [&](int j) {
        if (gemv) {
            for (int r = 0; r < n; r += 8)
                f[j](a.data() + r*k, b.data(), c[j].data() + r);
            return;
        }
        for (int col = 0; col < n; col += 8) {
            for (int t = 0; t < k; ++t)
                std::copy_n(b.data() + t*n + col, 8, panel.data() + t*8);
            for (int r = 0; r < n; ++r)
                f[j](a.data() + r*k, panel.data(), c[j].data() + r*n + col);
        }
    };
    driver(0);
    driver(1);
    require(std::memcmp(c[0].data(), c[1].data(), (gemv ? n : n*n)*sizeof(Acc)) == 0,
            "driver mismatch");
    measure(gemv ? "GEMV N" : "GEMM N", n, driver);
}

static void quad(void* libs[2], const char* name) {
    using Fn = void (*)(size_t, const int8_t*, const int8_t*, int32_t*, size_t);
    Fn f[] = {symbol<Fn>(libs[0], name), symbol<Fn>(libs[1], name)};
    alignas(64) int8_t a[8*512], b[8*512];
    fill(a, sizeof a, 587);
    fill(b, sizeof b, 588);
    for (int kp : {64, 256, 512}) {
        alignas(64) int32_t c[2][64] = {};
        auto call = [&](int j) { f[j](kp, a, b, c[j], 8); };
        call(0);
        call(1);
        require(std::memcmp(c[0], c[1], sizeof c[0]) == 0, "quad mismatch");
        // C += A*B. Reset outside the timer before every batch, including warmup.
        measure("quad kp", kp, call, [&](int j) { std::fill_n(c[j], 64, 0); });
    }
}

int main(int argc, char** argv) {
    require(argc == 4, "usage: native ORIGINAL PATCHED SYMBOL");
    void* libs[] = {load(argv[1]), load(argv[2])};
    const char* name = argv[3];
    if (!std::strcmp(name, "mtl5_quad_i8i32")) quad(libs, name);
    else if (!std::strcmp(name, "mtl5_row_f32f64_k64")) rows<float, double>(libs, name, 64, false);
    else if (!std::strcmp(name, "mtl5_gemv_i8i32_8x64")) rows<int8_t, int32_t>(libs, name, 64, true);
    else if (!std::strcmp(name, "mtl5_row_i8i32_k64")) rows<int8_t, int32_t>(libs, name, 64, false);
    else if (!std::strcmp(name, "mtl5_row_i8i32_k256")) rows<int8_t, int32_t>(libs, name, 256, false);
    else require(false, "unknown kernel");
}
