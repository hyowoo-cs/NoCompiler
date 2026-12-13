/* asurvey.c: gst_audio_converter on common audio conversions (format, channels, rate), FNV of the output;
 * SURVEY_MAPS=1 prints /proc/self/maps (scripts/hot.py). usage: asurvey [IN OUT INCH OUTCH INRATE OUTRATE] */
#include <gst/audio/audio.h>
#include <stdio.h>
#include <stdlib.h>

static void run(const char *in, const char *out, int ich, int och, int irate, int orate, int frames) {
  GstAudioInfo ii, oi;
  gst_audio_info_set_format(&ii, gst_audio_format_from_string(in), irate, ich, NULL);
  gst_audio_info_set_format(&oi, gst_audio_format_from_string(out), orate, och, NULL);
  GstAudioConverter *c = gst_audio_converter_new(GST_AUDIO_CONVERTER_FLAG_NONE, &ii, &oi, NULL);
  gsize n = 4800, on = gst_audio_converter_get_out_frames(c, n);
  gsize isz = n * GST_AUDIO_INFO_BPF(&ii), osz = (on + 64) * GST_AUDIO_INFO_BPF(&oi);
  guint8 *src = g_malloc(isz), *dst = g_malloc0(osz);
  guint32 s = 12345;
  for (gsize i = 0; i < isz; i++) { s = s * 1103515245u + 12345u; src[i] = s >> 23; }
  if (GST_AUDIO_INFO_IS_FLOAT(&ii)) /* keep floats finite and in range */
    for (gsize i = 0; i + 4 <= isz; i += 4) { float f = ((gint)(src[i] - 128)) / 128.0f; memcpy(src + i, &f, 4); }
  guint32 h = 2166136261u;
  for (int k = 0; k < frames; k++) {
    gpointer ip[1] = { src }, op[1] = { dst };
    gst_audio_converter_samples(c, 0, ip, n, op, on);
  }
  for (gsize i = 0; i < on * GST_AUDIO_INFO_BPF(&oi); i++) h = (h ^ dst[i]) * 16777619u;
  printf("%-5s %dch %d -> %-5s %dch %d  fnv=%08x\n", in, ich, irate, out, och, orate, h);
  gst_audio_converter_free(c); g_free(src); g_free(dst);
}

int main(int argc, char **argv) {
  gst_init(&argc, &argv);
  if (g_getenv("SURVEY_MAPS")) { gchar *m; if (g_file_get_contents("/proc/self/maps", &m, NULL, NULL)) fprintf(stderr, "%s", m); }
  int frames = g_getenv("FRAMES") ? atoi(g_getenv("FRAMES")) : 1;
  if (argc >= 7) { run(argv[1], argv[2], atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), atoi(argv[6]), frames); return 0; }
  run("S16LE", "S16LE", 2, 1, 48000, 48000, frames);
  run("S16LE", "S16LE", 1, 2, 48000, 48000, frames);
  run("S16LE", "F32LE", 2, 2, 48000, 48000, frames);
  run("F32LE", "S16LE", 2, 2, 48000, 48000, frames);
  run("S16LE", "S16LE", 2, 2, 44100, 48000, frames);
  run("S16LE", "S16LE", 2, 2, 48000, 16000, frames);
  run("S32LE", "S16LE", 2, 2, 48000, 48000, frames);
  run("U8", "S16LE", 1, 1, 8000, 8000, frames);
  run("S24LE", "S16LE", 2, 2, 48000, 48000, frames);
  return 0;
}
