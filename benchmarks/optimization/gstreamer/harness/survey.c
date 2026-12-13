/* survey.c: run gst_video_converter on common format pairs (and a scale) so GST_DEBUG=video-converter:6
 * / ORC_DEBUG show which path runs; also prints a checksum of the output frame (diff harness).
 * usage: survey [IN OUT [W H OW OH]] (no args: all pairs below) */
#include <gst/video/video.h>
#include <stdio.h>
#include <string.h>

static guint32 run(const char *in, const char *out, int w, int h, int ow, int oh, int frames) {
  GstVideoInfo ii, oi;
  gst_video_info_set_format(&ii, gst_video_format_from_string(in), w, h);
  gst_video_info_set_format(&oi, gst_video_format_from_string(out), ow, oh);
  /* SURVEY_METHOD=nearest|linear|cubic|…: the resampler method (videoconvertscale's default, "bilinear", is
   SURVEY_METHOD=linear SURVEY_MAXTAPS=2) */
  GstStructure *cfg = NULL;
  if (g_getenv("SURVEY_METHOD")) {
    GEnumClass *ec = g_type_class_ref(GST_TYPE_VIDEO_RESAMPLER_METHOD);
    GEnumValue *ev = g_enum_get_value_by_nick(ec, g_getenv("SURVEY_METHOD"));
    cfg = gst_structure_new("cfg", GST_VIDEO_CONVERTER_OPT_RESAMPLER_METHOD, GST_TYPE_VIDEO_RESAMPLER_METHOD,
                            ev ? ev->value : 1, NULL);
    /* the element's bilinear = linear with GST_VIDEO_RESAMPLER_OPT_MAX_TAPS 2 (SURVEY_MAXTAPS) */
    if (g_getenv("SURVEY_MAXTAPS"))
      gst_structure_set(cfg, GST_VIDEO_RESAMPLER_OPT_MAX_TAPS, G_TYPE_INT, atoi(g_getenv("SURVEY_MAXTAPS")), NULL);
  }
  GstVideoConverter *c = gst_video_converter_new(&ii, &oi, cfg);
  guint8 *src = g_malloc(ii.size), *dst = g_malloc0(oi.size);
  guint32 s = 12345;
  for (gsize i = 0; i < ii.size; i++) { s = s * 1103515245u + 12345u; src[i] = s >> 23; }
  GstVideoFrame fi, fo;
  GstBuffer *bi = gst_buffer_new_wrapped_full(0, src, ii.size, 0, ii.size, NULL, NULL);
  GstBuffer *bo = gst_buffer_new_wrapped_full(0, dst, oi.size, 0, oi.size, NULL, NULL);
  gst_video_frame_map(&fi, &ii, bi, GST_MAP_READ);
  gst_video_frame_map(&fo, &oi, bo, GST_MAP_WRITE);
  gint64 t0 = g_get_monotonic_time();
  for (int k = 0; k < frames; k++) gst_video_converter_frame(c, &fi, &fo);
  gint64 t1 = g_get_monotonic_time();
  guint32 h32 = 2166136261u;
  for (gsize i = 0; i < oi.size; i++) h32 = (h32 ^ dst[i]) * 16777619u;
  printf("%-6s -> %-6s %dx%d->%dx%d  fnv=%08x  %.1f ms/frame (qemu, not performance)\n", in, out, w, h, ow, oh,
         h32, (t1 - t0) / 1000.0 / frames);
  gst_video_frame_unmap(&fi); gst_video_frame_unmap(&fo);
  gst_buffer_unref(bi); gst_buffer_unref(bo);
  g_free(src); g_free(dst);
  gst_video_converter_free(c);
  return h32;
}

static void maps(void) {
  /* SURVEY_MAPS: the guest's mappings (for scripts/hot.py, which maps qemu exec-trace PCs to symbols) */
  if (!g_getenv("SURVEY_MAPS")) return;
  gchar *m = NULL;
  if (g_file_get_contents("/proc/self/maps", &m, NULL, NULL)) fprintf(stderr, "%s", m);
  g_free(m);
}

int main(int argc, char **argv) {
  gst_init(&argc, &argv);
  maps();
  int frames = g_getenv("FRAMES") ? atoi(g_getenv("FRAMES")) : 1;
  if (argc >= 3) {
    int w = argc > 3 ? atoi(argv[3]) : 640, h = argc > 4 ? atoi(argv[4]) : 480;
    run(argv[1], argv[2], w, h, argc > 5 ? atoi(argv[5]) : w, argc > 6 ? atoi(argv[6]) : h, frames);
    return 0;
  }
  static const char *pairs[][2] = {
    {"NV12", "RGB"}, {"NV12", "BGR"}, {"NV12", "BGRx"}, {"NV12", "RGBA"}, {"I420", "RGB"}, {"I420", "BGRx"},
    {"RGB", "I420"}, {"RGB", "NV12"}, {"BGR", "NV12"}, {"BGRx", "I420"}, {"BGRx", "NV12"}, {"RGBA", "NV12"},
    {"YUY2", "RGB"}, {"RGB", "BGR"}, {"RGB", "GRAY8"}, {"NV12", "I420"}, {"I420", "NV12"},
  };
  for (unsigned i = 0; i < G_N_ELEMENTS(pairs); i++) run(pairs[i][0], pairs[i][1], 640, 480, 640, 480, frames);
  run("I420", "I420", 640, 480, 320, 240, frames);
  run("NV12", "NV12", 1280, 720, 640, 360, frames);
  run("BGRx", "BGRx", 640, 480, 320, 240, frames);
  run("RGB", "RGB", 640, 480, 320, 240, frames);
  run("NV12", "BGRx", 1280, 720, 640, 360, frames);
  return 0;
}
