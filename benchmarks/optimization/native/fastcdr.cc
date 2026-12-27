#include "paired.h"
#include <cstdint>
#include <random>

using Transfer = size_t (*)(bool, bool, int, void*, char*, size_t);

Transfer api(const char* lib, const char* wrapper) {
    // Load the exact SONAME provider first in a fresh namespace per version.
    Lmid_t ns;
    require(dlinfo(load(lib), RTLD_DI_LMID, &ns) == 0, "missing namespace");
    return symbol<Transfer>(load(wrapper, ns), "transfer");
}

template<class T> void check(Transfer* fn, int n, bool big, bool timed) {
    std::mt19937 random(123 + n);
    std::vector<T> input(n), output(n + 1);
    std::vector<char> expected(n * sizeof(T) + 1, 42), bytes(expected.size());
    for (int i = 0; i < n; ++i) {
        input[i] = T(random());
        for (size_t j = 0; j < sizeof(T); ++j)
            expected[i * sizeof(T) + j] = char(unsigned(input[i]) >> (8 * (big ? sizeof(T)-1-j : j)));
    }
    for (bool read : {false, true}) {
        auto call = [&](int v) {
            size_t length = fn[v](read, big, sizeof(T), read ? output.data() : input.data(),
                                  bytes.data(), n);
            require(length == n * sizeof(T), "wrong cursor");
        };
        for (int v : {0, 1}) {
            std::fill(output.begin(), output.end(), 42);
            std::fill(bytes.begin(), bytes.end(), 42);
            if (read) bytes = expected;
            call(v);
            require(bytes == expected && output.back() == 42, "wire bytes or guard mismatch");
            if (read) require(std::equal(input.begin(), input.end(), output.begin()), "decode mismatch");
        }
        if (timed) {
            char label[32];
            std::snprintf(label, sizeof(label), "%s_%zu_%s", read ? "read" : "write",
                          sizeof(T)*8, big ? "BE" : "LE");
            measure(label, n, call);
        }
    }
}

int main(int, char** argv) {
    Transfer fn[] = {api(argv[1], argv[3]), api(argv[2], argv[3])};
    for (bool big : {true, false}) {
        for (int n = 0; n < 1000; ++n) {
            check<int16_t>(fn, n, big, false);
            check<int32_t>(fn, n, big, false);
        }
        for (int n : {16, 1024, 65536}) {
            if (!big && n != 1024) continue;
            check<int16_t>(fn, n, big, true);
            check<int32_t>(fn, n, big, true);
        }
    }
}
