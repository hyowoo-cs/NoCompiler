/* unpacktest FORMAT...: calls the format's unpack_func directly (flags 0 and GST_VIDEO_PACK_FLAG_TRUNCATE_RANGE,
   x = 0..3, y = 0..3, widths 1..67 and 640) on random planes and prints an FNV-1a hash of each output line, so
   two library builds can be compared with diff. Default format: I420_10LE. */
#include <gst/video/video.h>
#include <stdio.h>
#include <string.h>
static guint32 fnv(const guint8 *p, gsize n, guint32 h) { while (n--) { h ^= *p++; h *= 16777619u; } return h; }
int main(int argc, char **argv) {
  gst_init(NULL, NULL);
  for (int a = 1; a < (argc > 1 ? argc : 2); a++) {
    GstVideoFormat fmt = gst_video_format_from_string(argc > 1 ? argv[a] : "I420_10LE");
    const GstVideoFormatInfo *info = gst_video_format_get_info(fmt);
    int W = 704, H = 4, stride[4] = {0};
    gpointer data[4] = {0};
    guint32 seed = 777;
    for (int p = 0; p < GST_VIDEO_FORMAT_INFO_N_PLANES(info); p++) {
      stride[p] = W * 8;
      guint8 *b = g_malloc(stride[p] * H);
      for (int i = 0; i < stride[p] * H; i++) { seed = seed * 1103515245u + 12345u; b[i] = seed >> 16; }
      data[p] = b;
    }
    guint16 *dest = g_malloc(W * 8 + 64);
    guint32 h = 2166136261u;
    for (int fl = 0; fl < 2; fl++)
      for (int x = 0; x < 4; x++)
        for (int y = 0; y < 4; y++)
          for (int w = 1; w <= 68; w++) {
            int width = w == 68 ? 640 : w;
            memset(dest, 0xa5, W * 8 + 64);
            info->unpack_func(info, fl ? GST_VIDEO_PACK_FLAG_TRUNCATE_RANGE : 0, dest, data, stride, x, y, width);
            h = fnv((guint8 *)dest, W * 8 + 64, h);
          }
    printf("%s fnv=%08x\n", info->name, h);
  }
  return 0;
}
