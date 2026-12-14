// Synthetic LiDAR workload for OctoMap (profiling / qemu sanity runs; not a performance measurement).
// A 32-beam x 1024-column spinning scan of a box-shaped room with a few pillars, inserted from N poses,
// then point queries (search) and castRay. Usage: bench_lidar [scans=8] [res=0.05]
#include <octomap/octomap.h>
#include <cmath>
#include <cstdio>
#include <cstdlib>
using namespace octomap;
static float hit(float ox, float oy, float oz, float dx, float dy, float dz) {
  // room [-15,15]x[-15,15]x[-1,4]; pillars at (5,5),(−6,3),(2,−7) radius 0.5
  float t = 1e9f;
  auto slab = [&](float o, float d, float lo, float hi) {
    if (d > 1e-6f) t = std::fmin(t, (hi - o) / d);
    if (d < -1e-6f) t = std::fmin(t, (lo - o) / d);
  };
  slab(ox, dx, -15, 15); slab(oy, dy, -15, 15); slab(oz, dz, -1, 4);
  const float px[3] = {5, -6, 2}, py[3] = {5, 3, -7};
  for (int i = 0; i < 3; ++i) {
    float fx = ox - px[i], fy = oy - py[i];
    float a = dx * dx + dy * dy, b = 2 * (fx * dx + fy * dy), c = fx * fx + fy * fy - 0.25f;
    float disc = b * b - 4 * a * c;
    if (a > 1e-9f && disc >= 0) { float s = (-b - std::sqrt(disc)) / (2 * a); if (s > 0) t = std::fmin(t, s); }
  }
  return t;
}
int main(int argc, char** argv) {
  int scans = argc > 1 ? atoi(argv[1]) : 8;
  double res = argc > 2 ? atof(argv[2]) : 0.05;
  OcTree tree(res);
  for (int s = 0; s < scans; ++s) {
    float ox = -3.0f + 0.7f * s, oy = 1.0f - 0.3f * s, oz = 0.8f;
    Pointcloud pc;
    for (int b = 0; b < 32; ++b) {
      float el = (-15.0f + 30.0f * b / 31.0f) * float(M_PI) / 180.0f;
      for (int c = 0; c < 1024; ++c) {
        float az = 2.0f * float(M_PI) * c / 1024.0f;
        float dx = std::cos(el) * std::cos(az), dy = std::cos(el) * std::sin(az), dz = std::sin(el);
        float t = hit(ox, oy, oz, dx, dy, dz);
        if (t < 30.0f) pc.push_back(ox + t * dx, oy + t * dy, oz + t * dz);
      }
    }
    tree.insertPointCloud(pc, point3d(ox, oy, oz), 30.0);
  }
  size_t occ = 0, q = 0;
  for (float x = -14.5f; x < 14.5f; x += 0.25f)
    for (float y = -14.5f; y < 14.5f; y += 0.25f)
      for (float z = -0.5f; z < 3.5f; z += 0.25f) {
        OcTreeNode* n = tree.search(x, y, z); ++q;
        if (n && tree.isNodeOccupied(n)) ++occ;
      }
  size_t rays = 0;
  for (int c = 0; c < 4096; ++c) {
    float az = 2.0f * float(M_PI) * c / 4096.0f; point3d end;
    if (tree.castRay(point3d(0, 0, 0.8f), point3d(std::cos(az), std::sin(az), 0.05f), end, true, 40.0)) ++rays;
  }
  printf("leafs=%zu nodes=%zu queries=%zu occupied=%zu rays_hit=%zu\n", tree.getNumLeafNodes(), tree.size(), q, occ, rays);
  return 0;
}
