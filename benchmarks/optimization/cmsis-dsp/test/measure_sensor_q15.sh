#!/usr/bin/env bash
# Usage: measure_sensor_q15.sh ORIGINAL.elf CANDIDATE.elf
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 "$here/../../cmsis-nn/cortex-m/scripts/diff_inplace.py" "$1" "$2"     "$here/measure_sensor_q15.c" arm_fir_q15=fir arm_power_q15=power arm_dot_prod_q15=dot > "$tmp"
python3 - "$tmp" <<'PY'
from pathlib import Path
from statistics import median
from struct import iter_unpack
import sys

samples = list(iter_unpack("<QqqQqq", Path(sys.argv[1]).read_bytes()))
if len(samples) != 12 or any(result[1:3] != result[4:6] for result in samples):
    raise SystemExit("Sensor pipeline outputs differ")
count = 128 * 2000
print(f"Baseline median:  {median(result[0] for result in samples) / count:.2f} ns/sample")
print(f"Candidate median: {median(result[3] for result in samples) / count:.2f} ns/sample")
PY
