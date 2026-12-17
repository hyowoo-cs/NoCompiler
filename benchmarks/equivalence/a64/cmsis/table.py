#!/usr/bin/env python3
"""Summarize CMSIS JSONL. Keep proof, differential test and baseline counts separate."""
import collections
import json
import sys
from run import accepted


def classification(row):
    if row.get('verdict') != 'accept':
        return 'rejected' if row.get('verdict') == 'reject' else 'error or missing'
    if row.get('mode') == 'exploration':
        return 'bound exploration'
    attempts = row.get('attempts')
    if (row.get('mode') != 'fixed' or not attempts or not accepted(attempts[-1], row.get('sha256'))
            or not row.get('sha256') or not row.get('eps')):
        return 'unverified record'
    if row['cand'] == 'ref':
        return 'reference check'
    if row.get('identical_code') is not False:
        return 'identical or unverified code'
    if row.get('test') != 'pass' or row.get('observed_error'):
        return 'proof accepted, test failed or missing'
    return 'variant passed proof and test'


def cell(value):
    if value is None:
        return '—'
    if isinstance(value, float):
        return f'{value:.5g}'
    return str(value).replace('|', r'\|').replace('\n', ' ')


def table(rows):
    counts = collections.defaultdict(collections.Counter)
    seen = set()
    print('| function | variant | input domain | tolerance | verdict | run class | test | abs | rel | zero mismatches | sign changes | all s | failed s | inference s | Lean proof s | bound run s | final proof attempt s | assumptions | diagnostic |')
    print('|' + '---|' * 19)
    for row in rows:
        key = (row['func'], row['cand'])
        if key in seen:
            raise ValueError(f'duplicate pair {key}')
        seen.add(key)
        label = classification(row)
        n, k = row.get('trip_max'), row.get('trip_multiple')
        domain = f'n ≤ {n}, n % {k} = 0' if n and k else 'unspecified domain'
        counts[(domain, row.get('eps'))][label] += 1
        errors = [str(row[k]) for k in ('why', 'error', 'observed_error') if row.get(k)]
        fields = [*key, domain, row.get('eps'), row.get('verdict'), label, row.get('test'),
                  row.get('observed_abs'), row.get('observed_rel'), row.get('zero_mismatches'),
                  row.get('signed_zero_changes'), row.get('seconds'), row.get('failed_seconds'),
                  row.get('infer_seconds'), row.get('kernel_seconds'), row.get('bound_search_seconds'),
                  row.get('final_attempt_seconds'), row.get('assumptions'), ' / '.join(errors)]
        print('| ' + ' | '.join(map(cell, fields)) + ' |')
    print()
    for (domain, eps), group in counts.items():
        print(f'### {domain}, ε = {cell(eps)}')
        for name, count in group.most_common():
            print(f'- {name}: {count}')
        print()


if __name__ == '__main__':
    with open(sys.argv[1]) as source:
        table(json.loads(line) for line in source)
