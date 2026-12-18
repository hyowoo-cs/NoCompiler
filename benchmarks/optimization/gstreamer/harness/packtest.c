#include <gst/video/video.h>
#include <stdio.h>
#include <string.h>

enum { MaxWidth = 1920, BufferSize = 4 * MaxWidth + 128 };

static guint32 checksum(const guint8 *data, gsize size, guint32 hash)
{
    for (gsize i = 0; i < size; ++i)
        hash = (hash ^ data[i]) * 16777619u;
    return hash;
}

int main(void)
{
    const GstVideoFormat formats[] = {
        GST_VIDEO_FORMAT_RGB, GST_VIDEO_FORMAT_BGR, GST_VIDEO_FORMAT_I420_10LE, GST_VIDEO_FORMAT_NV12_10LE40,
        GST_VIDEO_FORMAT_P010_10LE, GST_VIDEO_FORMAT_v210,
    };
    static guint8 src[2 * BufferSize];
    static guint8 dst[3][BufferSize];
    guint32 rng = 12345;

    for (gsize f = 0; f < G_N_ELEMENTS(formats); ++f) {
        const GstVideoFormatInfo *info = gst_video_format_get_info(formats[f]);
        guint32 hash = 2166136261u;
        for (int width_index = 0; width_index <= 130; ++width_index) {
            const int width = width_index == 129 ? 640 : width_index == 130 ? MaxWidth : width_index;
            for (int shift = 0; shift < 16; ++shift) {
                const int stride[GST_VIDEO_MAX_PLANES] = {
                    3 * MaxWidth + 32, 3 * MaxWidth + 32, 3 * MaxWidth + 32,
                };
                gpointer planes[GST_VIDEO_MAX_PLANES] = {
                    dst[0] + 16 + shift, dst[1] + 16 + shift, dst[2] + 16 + shift,
                };
                for (int i = 0; i < BufferSize; ++i) {
                    rng = rng * 1664525u + 1013904223u;
                    src[i] = rng >> 24;
                }
                memset(dst, 0xa5, sizeof dst);
                const int bytes_per_pixel = f < 2 ? 4 : 8;
                info->pack_func(info, 0, src + shift, bytes_per_pixel * width, planes,
                                stride, GST_VIDEO_CHROMA_SITE_NONE, 0, width);
                hash = checksum(&dst[0][0], sizeof dst, hash);
            }
        }
        printf("%s %08x\n", info->name, hash);
    }
    return 0;
}
