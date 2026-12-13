/* mixtest: GstAudioChannelMixer on S16 interleaved (gst_audio_channel_mixer_mix_int16_interleaved_interleaved)
   for in/out channel counts 1..8, random samples (full range, so the clamp saturates) and the default
   channel positions, then dense random matrices (no zero coefficient, so not the sparse mixer) for
   in/out 1..9; prints an FNV-1a hash of each output. Compare two library builds with diff. */
#include <gst/audio/audio.h>
#include <stdio.h>
#include <string.h>
static guint32 fnv(const guint8 *p, gsize n) { guint32 h = 2166136261u; while (n--) { h ^= *p++; h *= 16777619u; } return h; }
int main(void) {
  gst_init(NULL, NULL);
  static const int chs[] = {1, 2, 3, 4, 5, 6, 8};
  guint32 seed = 12345;
  for (int a = 0; a < 7; a++)
    for (int b = 0; b < 7; b++) {
      int ic = chs[a], oc = chs[b];
      GstAudioChannelPosition ip[8], op[8];
      gst_audio_channel_positions_from_mask(ic, gst_audio_channel_get_fallback_mask(ic), ip);
      gst_audio_channel_positions_from_mask(oc, gst_audio_channel_get_fallback_mask(oc), op);
      GstAudioChannelMixer *m = gst_audio_channel_mixer_new(0, GST_AUDIO_FORMAT_S16, ic, ip, oc, op);
      if (!m) { printf("%d->%d none\n", ic, oc); continue; }
      for (int n = 0; n < 4; n++) {
        int samples = n == 0 ? 1 : n == 1 ? 7 : n == 2 ? 64 : 1031;
        gint16 *in = g_new(gint16, samples * ic), *out = g_new0(gint16, samples * oc);
        for (int i = 0; i < samples * ic; i++) {
          seed = seed * 1103515245u + 12345u;
          in[i] = (i & 3) == 0 ? ((seed >> 16) & 1 ? 32767 : -32768) : (gint16)(seed >> 8);
        }
        gpointer ia[1] = {in}, oa[1] = {out};
        gst_audio_channel_mixer_samples(m, ia, oa, samples);
        printf("%d->%d n=%d passthrough=%d fnv=%08x\n", ic, oc, samples, gst_audio_channel_mixer_is_passthrough(m),
               fnv((guint8 *)out, samples * oc * 2));
        g_free(in); g_free(out);
      }
      gst_audio_channel_mixer_free(m);
    }
  for (int ic = 1; ic <= 9; ic++)
    for (int oc = 1; oc <= 9; oc++) {
      gfloat **mat = g_new(gfloat *, ic);
      for (int i = 0; i < ic; i++) {
        mat[i] = g_new(gfloat, oc);
        for (int o = 0; o < oc; o++) { seed = seed * 1103515245u + 12345u; mat[i][o] = ((gint)(seed >> 8 & 0xffff) - 32768) / 16384.0f + 0.01f; }
      }
      GstAudioChannelMixer *m = gst_audio_channel_mixer_new_with_matrix(0, GST_AUDIO_FORMAT_S16, ic, oc, mat);
      int samples = 257;
      gint16 *in = g_new(gint16, samples * ic), *out = g_new0(gint16, samples * oc);
      for (int i = 0; i < samples * ic; i++) { seed = seed * 1103515245u + 12345u; in[i] = (gint16)(seed >> 8); }
      gpointer ia[1] = {in}, oa[1] = {out};
      gst_audio_channel_mixer_samples(m, ia, oa, samples);
      printf("dense %d->%d fnv=%08x\n", ic, oc, fnv((guint8 *)out, samples * oc * 2));
      g_free(in); g_free(out); gst_audio_channel_mixer_free(m); /* frees mat */
    }
  if (g_getenv("SURVEY_MAPS")) { gchar *mp; if (g_file_get_contents("/proc/self/maps", &mp, NULL, NULL)) fprintf(stderr, "%s", mp); }
  return 0;
}
