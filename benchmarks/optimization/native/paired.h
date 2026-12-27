#pragma once
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <dlfcn.h>
#include <vector>

inline void require(bool ok, const char* message) {
    if (!ok) {
        std::fprintf(stderr, "%s\n", message);
        std::exit(1);
    }
}

inline void* load(const char* file, Lmid_t ns = LM_ID_NEWLM) {
    void* lib = dlmopen(ns, file, RTLD_NOW | RTLD_LOCAL);
    if (!lib) require(false, dlerror());
    return lib;
}

template<class Fn> Fn symbol(void* lib, const char* name) {
    auto fn = reinterpret_cast<Fn>(dlsym(lib, name));
    if (!fn) require(false, dlerror());
    return fn;
}

inline long now_ns() {
    timespec ts;
    require(clock_gettime(CLOCK_MONOTONIC_RAW, &ts) == 0, "clock failed");
    return ts.tv_sec * 1000000000L + ts.tv_nsec;
}

template<class Call, class Prepare> void measure(const char* name, int size, Call call, Prepare prepare) {
    auto batch = [&](int variant, int count) {
        prepare(variant);
        long start = now_ns();
        for (int i = 0; i < count; ++i) call(variant);
        return now_ns() - start;
    };
    int count = 1;
    while (batch(0, count) < 3000000) count *= 2;
    batch(1, count);
    std::vector<double> times[2], ratios;
    for (int i = 0; i < 20; ++i) {
        for (int j : {i % 2, 1 - i % 2})
            times[j].push_back(double(batch(j, count)) / count);
        ratios.push_back(times[0].back() / times[1].back());
    }
    for (auto* v : {&times[0], &times[1], &ratios}) std::sort(v->begin(), v->end());
    auto median = [](const auto& v) { return (v[9] + v[10]) / 2; };
    std::printf("%-18s %6d %10.1f -> %10.1f ns  %.3fx [%.3f, %.3f]\n",
                name, size, median(times[0]), median(times[1]), median(ratios),
                (ratios[4]+ratios[5])/2, (ratios[14]+ratios[15])/2);
}

template<class Call> void measure(const char* name, int size, Call call) {
    measure(name, size, call, [](int) {});
}
