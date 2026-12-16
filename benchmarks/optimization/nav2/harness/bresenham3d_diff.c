#include <stdint.h>
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
extern uint64_t original(unsigned,unsigned,unsigned,unsigned);
extern uint64_t candidate(unsigned,unsigned,unsigned,unsigned);
int main(void) {
  for (unsigned major = 1; major < 256; ++major)
    for (unsigned error = 0; error < 2 * major; ++error)
      for (int sign = -1; sign <= 1; sign += 2)
        assert(original(error, major, sign * 256, 32768) ==
               candidate(error, major, sign * 256, 32768));
  puts("130560 matching minor-axis steps");
}
