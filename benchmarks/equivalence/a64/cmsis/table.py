#!/usr/bin/env python3
"""Summarize res.jsonl (run.py) as markdown: a table per pair (verdict, bound, proof time, observed
error under qemu, cause when not proved) and the causes counted.  usage: table.py RES.jsonl"""
import collections, json, sys

def cause(r):
    w = r.get('why') or r.get('error') or ''
    if r.get('verdict') == 'accept':
        return ''
    if '0 cuts' in w:
        return 'loop shapes do not match (no cut pair)'
    if 'scalar remainder' in w:
        return 'reduction with a vector loop and a scalar remainder'
    if 'accumulators are' in w:
        return 'two accumulators (unrolled reduction)'
    if 'timed out' in w:
        return 'timeout (REL_TIMEOUT)'
    if 'stage 1' in w:
        return 'rejected at stage 1'
    return w[:80]

rows = [json.loads(l) for l in open(sys.argv[1])]
print('| function | candidate | verdict | lanes | bound | proof s | observed abs | observed rel | cause |')
print('|---|---|---|---|---|---|---|---|---|')
f = lambda r, k: ('%.2g' % r[k]) if isinstance(r.get(k), (int, float)) else ''
for r in rows:
    print(f"| {r['func']} | {r['cand']} | {r.get('verdict', '')} | {r.get('lanes') or ''} | {f(r, 'bound')} | "
          f"{f(r, 'seconds')} | {f(r, 'observed_abs')} | {f(r, 'observed_rel')} | {cause(r)} |")
print()
c = collections.Counter(cause(r) or 'proved' for r in rows)
for k, v in c.most_common():
    print(f'- {k}: {v}')
