#!/usr/bin/env python3
"""CMSIS-DSP f32 evaluation: prove each candidate against the portable reference (nocompiler-rel
prove --approx), and measure the observed error by differential testing under qemu.
usage: run.py BIN SDIR SYSROOT OUT.jsonl [FUNC ...]"""
import json, math, os, re, subprocess, sys, time

BIN, SDIR, SR, OUT = sys.argv[1:5]
ONLY = sys.argv[5:]
N = 1000
KIND = {
    'dot_prod': 'reduce2', 'power': 'stat1', 'mean': 'stat1', 'rms': 'stat1',
    'scale': 'map1s', 'offset': 'map1s', 'add': 'map2', 'mult': 'map2',
    'negate': 'map1', 'abs': 'map1',
}
FLAGS = {
    'reduce2': f'--fp-out x3 --fp-trip x2:{N} --fp-array x0:1 --fp-array x1:1',
    'stat1': f'--fp-out x2 --fp-trip x1:{N} --fp-array x0:1',
    'map2': f'--fp-aout x2 --fp-trip x3:{N} --fp-array x0:1 --fp-array x1:1',
    'map1s': f'--fp-aout x1 --fp-trip x2:{N} --fp-array x0:1 --fp-in s0:1',
    'map1': f'--fp-aout x1 --fp-trip x2:{N} --fp-array x0:1',
}
CANDS = ['ref', 'fma', 'unroll', 'o3', 'o3fast', 'neon', 'vec2', 'vec2fast', 'vec4fast']
if os.environ.get('CANDS'):
    CANDS = os.environ['CANDS'].split(',')
# per candidate: the unrolled loop (ARM_MATH_LOOPUNROLL) pairs with the plain one when the trip
# count is a multiple of 4 (an assumption of the theorem, listed in the report; with a typed
# signature `where 4 | n` it is entailed)
EXTRA = {'unroll': ['--fp-trip-multiple', '4', '--fp-unroll', '4'],
         # ARM_MATH_NEON: a .4s loop counting n >> 2, its straight-line remainder skipped
         'neon': ['--fp-trip-multiple', '4']}

def prove(f, v, eps, lanes, bound):
    args = [BIN, 'prove', f'{SDIR}/{f}.ref.s:arm_{f}_f32', f'{SDIR}/{f}.{v}.s:arm_{f}_f32',
            '--outs', '', '--approx', eps, '--fp32'] + FLAGS[KIND[f]].split() + EXTRA.get(v, [])
    if lanes:
        args += ['--fp-lanes', lanes]
    if bound:
        args += ['--approx-bound']
    t = time.time()
    p = subprocess.run(args, capture_output=True, text=True, env=dict(os.environ, REL_TIMEOUT='120'))
    secs = time.time() - t
    try:
        j = json.loads(p.stdout.strip().splitlines()[-1])
    except Exception:
        j = {'verdict': 'none', 'error': p.stderr[-300:]}
    return j, secs

def up(x):
    """x rounded up to two significant digits, as text."""
    if x <= 0:
        return '0'
    e = math.floor(math.log10(x)) - 1
    m = math.ceil(x / 10 ** e * (1 + 1e-12))
    return f'{m}e{e}'

def why(j):
    w = j.get('why') or j.get('error') or j.get('run', {}).get('exit_reason')
    if isinstance(w, list):
        w = w[0] if w else None
    return (str(w) if w else '')[:300]

HARNESS = r'''
#include <stdio.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
typedef float f32;
static uint64_t s = 88172645463325252ull;
static f32 rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (f32)((double)(s >> 11) / 9007199254740992.0 * 2.0 - 1.0); }
%(decl)s
int main(void) {
  static f32 a[%(N)d + 8], b[%(N)d + 8], o1[%(N)d + 8], o2[%(N)d + 8];
  double maxd = 0, maxr = 0;
  for (int t = 0; t < 2000; t++) {
    uint32_t n = t < 1000 ? %(N)d : (uint32_t)((s >> 20) %% (%(N)d + 1));
    for (int i = 0; i < %(N)d + 8; i++) { a[i] = rnd(); b[i] = rnd(); }
    f32 k = rnd();
    memset(o1, 0, sizeof o1); memset(o2, 0, sizeof o2);
    %(call)s
    for (uint32_t i = 0; i < %(m)s; i++) {
      double d = fabs((double)o1[i] - (double)o2[i]);
      if (d > maxd) maxd = d;
      if (o1[i] != 0) { double r = d / fabs((double)o1[i]); if (r > maxr) maxr = r; }
    }
  }
  printf("%%.6e %%.6e\n", maxd, maxr);
  return 0;
}
'''
CALL = {
    'reduce2': ('void ref(const f32*,const f32*,uint32_t,f32*); void cand(const f32*,const f32*,uint32_t,f32*);',
                'ref(a,b,n,o1); cand(a,b,n,o2);', '1'),
    'stat1': ('void ref(const f32*,uint32_t,f32*); void cand(const f32*,uint32_t,f32*);',
              'if (n == 0) n = 1; ref(a,n,o1); cand(a,n,o2);', '1'),
    'map2': ('void ref(const f32*,const f32*,f32*,uint32_t); void cand(const f32*,const f32*,f32*,uint32_t);',
             'ref(a,b,o1,n); cand(a,b,o2,n);', 'n'),
    'map1s': ('void ref(const f32*,f32,f32*,uint32_t); void cand(const f32*,f32,f32*,uint32_t);',
              'ref(a,k,o1,n); cand(a,k,o2,n);', 'n'),
    'map1': ('void ref(const f32*,f32*,uint32_t); void cand(const f32*,f32*,uint32_t);',
             'ref(a,o1,n); cand(a,o2,n);', 'n'),
}

def difftest(f, v):
    d = f'{OUT}.d/{f}.{v}'
    os.makedirs(d, exist_ok=True)
    k = KIND[f]
    decl, call, m = CALL[k]
    open(f'{d}/h.c', 'w').write(HARNESS % dict(decl=decl, call=call, m=m, N=N))
    for side, var in (('ref', 'ref'), ('cand', v)):
        subprocess.run(['llvm-objcopy', f'--redefine-sym=arm_{f}_f32={side}',
                        f'{SDIR}/{f}.{var}.o', f'{d}/{side}.o'], check=True)
    cc = ['clang', '--target=aarch64-linux-gnu', f'--sysroot={SR}', '-fuse-ld=lld', '-static', '-O1',
          f'{d}/h.c', f'{d}/ref.o', f'{d}/cand.o', '-lm', '-o', f'{d}/h']
    subprocess.run(cc, check=True, capture_output=True)
    p = subprocess.run(['qemu-aarch64-static', f'{d}/h'], capture_output=True, text=True, check=True)
    a, r = p.stdout.split()
    return float(a), float(r)

out = open(OUT, 'a')
for f in KIND:
    if ONLY and f not in ONLY:
        continue
    for v in CANDS:
        if not os.path.exists(f'{SDIR}/{f}.{v}.s'):
            continue
        rec = {'func': f, 'cand': v}
        try:
            rec['observed_abs'], rec['observed_rel'] = difftest(f, v)
        except Exception as e:
            rec['observed_error'] = str(e)[:200]
        # the lane hint the candidate's shape suggests first (`vec2`: two lanes), then the others
        first = '1:2' if v.startswith('vec2') else '1:4' if v != 'ref' and v != 'fma' else None
        order = [first] + [x for x in (None, '1:2', '1:4', '1:8') if x != first]
        for lanes in order:
            j, secs = prove(f, v, '1', lanes, True)
            # a map loop's bound is a search of many checks (`minEps`), too slow for a long check
            # (a vector loop with its remainder): without it, the least of a few tolerances
            if 'timed out' in why(j) and KIND[f].startswith('map'):
                for e in ('0', '1e-7', '1e-6', '1e-5', '1'):
                    j, secs = prove(f, v, e, lanes, False)
                    if j.get('verdict') == 'accept':
                        rec.update(lanes=lanes, eps=e, verdict='accept', proof=j.get('proof'),
                                   seconds=round(secs, 1), bound_note='least eps of 0, 1e-7, 1e-6, 1e-5, 1')
                        break
                    if 'timed out' in why(j):
                        break
                if rec.get('verdict') == 'accept':
                    rec.pop('why', None)
                    break
            if j.get('verdict') == 'accept':
                rec['lanes'] = lanes
                b = j.get('bound')
                rec['bound'] = b
                eps = up(b) if b is not None else '1'
                j2, secs2 = prove(f, v, eps, lanes, False)
                rec['eps'] = eps
                rec.pop('why', None)
                rec['verdict'] = j2.get('verdict')
                rec['proof'] = j2.get('proof')
                rec['seconds'] = round(secs2, 1)
                if j2.get('verdict') != 'accept':
                    rec['why'] = why(j2)
                break
            rec['why'] = why(j)
            rec['verdict'] = j.get('verdict')
        print(json.dumps(rec), flush=True)
        out.write(json.dumps(rec) + '\n')
        out.flush()
