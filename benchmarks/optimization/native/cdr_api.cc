#include <fastcdr/Cdr.h>
using namespace eprosima::fastcdr;

extern "C" size_t transfer(bool read, bool big, int width, void* data, char* bytes, size_t n) {
    FastBuffer buffer(bytes, n * width);
    Cdr cdr(buffer, big ? Cdr::BIG_ENDIANNESS : Cdr::LITTLE_ENDIANNESS);
    auto run = [&](auto* array) {
        if (read) cdr.deserialize_array(array, n);
        else cdr.serialize_array(array, n);
    };
    if (width == 2) run(static_cast<int16_t*>(data));
    else run(static_cast<int32_t*>(data));
    return cdr.get_serialized_data_length();
}
