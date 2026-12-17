"""Run with python3 -B test_reporting.py. The harness tests use the host C compiler."""
import contextlib
import io
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from types import SimpleNamespace

import run
import table


class Reporting(unittest.TestCase):
    def test_reject_without_reason(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            table.table([dict(func='dot_prod', cand='example', verdict='reject', why='')])
        self.assertIn('rejected: 1', out.getvalue())
        self.assertNotIn('proved', out.getvalue())

    def test_domains(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            table.table(dict(func="add", cand=v, verdict="reject", eps="1e-6",
                             trip_max=run.N, trip_multiple=run.trip_multiple(v))
                        for v in ("ref", "neon", "unroll"))
        self.assertIn("n % 4 = 0, ε = 1e-6\n- rejected: 2", out.getvalue())
        self.assertIn("n % 1 = 0, ε = 1e-6\n- rejected: 1", out.getvalue())

    def test_duplicate(self):
        row = dict(func='add', cand='fma', verdict='reject')
        with contextlib.redirect_stdout(io.StringIO()), self.assertRaises(ValueError):
            table.table([row, row])

    def test_fixed_tolerance_and_controls(self):
        args = SimpleNamespace(eps='1e-6', explore_bound=False, timeout=5, bin='rel')
        digest = run.hashlib.sha256(b'fixture').hexdigest()
        report = dict(theorem='RelCheck.bound_approx', elf_binding=dict(left=digest, right=digest),
                      verdict='accept', status='proved', proof='approx-partial',
                      assumptions=['array x0:1'], infer_seconds=2, kernel_seconds=1)
        with tempfile.TemporaryDirectory() as tmp:
            elf = Path(tmp) / 'test.elf'
            elf.write_bytes(b'fixture')
            with patch.object(run, 'build', return_value=elf), \
                    patch.object(run, 'code_hashes', return_value={'ref': 'a', 'cand': 'b'}), \
                    patch.object(run, 'difftest', return_value={'observed_abs': 0}), \
                    patch.object(run.subprocess, 'run', side_effect=[
                        subprocess.CompletedProcess([], 1, '{"verdict":"reject"}', ''),
                        subprocess.CompletedProcess([], 0, run.json.dumps(report), '')]):
                row = run.evaluate(args, 'add', 'fma')
        self.assertEqual(len(row['attempts']), 2)
        for attempt in row['attempts']:
            cmd = attempt['command']
            self.assertEqual(cmd[cmd.index('--approx') + 1], '1e-6')
            self.assertNotIn('--approx-bound', cmd)
            self.assertEqual(cmd[2:4], [f'{elf}:ref', f'{elf}:cand'])
        self.assertEqual(row['failed_seconds'], row['attempts'][0]['seconds'])
        self.assertEqual(row['assumptions'], report['assumptions'])
        self.assertEqual(table.classification(row), 'variant passed proof and test')
        for fields in (dict(cand='ref'), dict(identical_code=True), dict(mode='exploration'), dict(test='error'),
                       dict(observed_error='crash'), dict(test='exceeds tolerance')):
            self.assertNotEqual(table.classification(dict(row, **fields)), 'variant passed proof and test')
        self.assertEqual(table.classification(dict(row, sha256='mismatched')), 'unverified record')
        row['attempts'][-1]['exit_code'] = 1
        self.assertEqual(table.classification(row), 'unverified record')

    def test_metrics(self):
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp) / 'h'
            for left, right in [('0.5', 'NAN'), ('NAN', '0'), ('0', 'INFINITY'),
                                ('-INFINITY', '0'), ('0', '-0.0'), ('0', '0.1'), ('1e-30', '0')]:
                code = run.HARNESS % dict(decl='', call=f'o1[0]={left}; o2[0]={right};',
                                          m='1', domain='', N=1)
                subprocess.run(['cc', '-x', 'c', '-', '-o', exe, '-lm'], input=code, text=True, check=True)
                p = subprocess.run([exe], capture_output=True, text=True)
                if 'NAN' in (left, right) or 'INFINITY' in left + right:
                    self.assertNotEqual(p.returncode, 0)
                    self.assertIn('non-finite', p.stderr)
                else:
                    self.assertEqual(p.returncode, 0)
                    absolute, relative, zeros, mismatch, signs = map(float, p.stdout.split())
                    if right == '-0.0':
                        self.assertEqual((absolute, signs), (0, 2000))
                    elif left == '0':
                        self.assertEqual((zeros, mismatch), (2000, 2000))
                    else:
                        self.assertEqual(relative, 1)


if __name__ == '__main__':
    unittest.main()
