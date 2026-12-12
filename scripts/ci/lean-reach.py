#!/usr/bin/env python3
"""Per layer: modules under NoCompiler/<layer>/ not reachable from the layer's aggregate; and modules
not reachable from NoCompiler (root). Run from lean/ (scripts/ci/lean-reach.py, from the repository root: python3 scripts/ci/lean-reach.py). Exit 1 on any gap."""
import os, re, sys
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'lean'))
srcs = ['.'] + [os.path.join('isa', d) for d in os.listdir('isa')]
path = {}
for s in srcs:
    for dp, _, fs in os.walk(os.path.join(s, 'NoCompiler')):
        for f in fs:
            if f.endswith('.lean'):
                p = os.path.join(dp, f)
                path[os.path.relpath(p, s)[:-5].replace('/', '.')] = p
path['NoCompiler'] = 'NoCompiler.lean'
imp = {}
for m, p in path.items():
    imp[m] = [x for x in re.findall(r'^import\s+(\S+)', open(p).read(), re.M) if x in path]
def closure(roots):
    seen, st = set(), list(roots)
    while st:
        m = st.pop()
        if m in seen or m not in imp: continue
        seen.add(m); st.extend(imp[m])
    return seen
layers = ['Core', 'Logic', 'Machine', 'Typed', 'Rel', 'ISA.RV64', 'ISA.AArch64', 'ISA.Armv7EM', 'Deployment', 'Tactic', 'Crc']
skip = lambda m: '.Internal.' in m
bad = 0
for L in layers:
    agg = 'NoCompiler.' + L
    mods = [m for m in path if m.startswith(agg + '.') and not skip(m)]
    if agg not in path:
        print(f'{L}: NO AGGREGATE ({len(mods)} modules)'); bad += 1; continue
    miss = sorted(set(mods) - closure([agg]))
    print(f'{L}: {len(mods)} modules, {len(miss)} not reached from {agg}')
    for m in miss[: int(os.environ.get('N', '0'))]: print('   ', m)
    bad += len(miss)
root = closure(['NoCompiler'])
miss = sorted(m for m in path if m not in root and not skip(m))
print(f'root: {len(miss)} not reached from NoCompiler')
for m in miss: print('   ', m)
rootimps = imp['NoCompiler']
extra = [m for m in rootimps if m not in ['NoCompiler.' + L for L in layers]]
print(f'root imports beyond aggregates: {len(extra)}')
sys.exit(1 if bad or miss or extra else 0)
