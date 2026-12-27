#!/bin/bash
# Usage: check-rdm.sh REFERENCE.so PATCHED.so
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
nc=${NOCOMPILER:-"$dir/../../../../target/release/nocompiler"}
report=$(dirname "$2")/add-rdm.json
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
"$nc" equiv prove "$1:baseline_add" "$2:baseline_add" \
    --in-place --strategy path --cert "$dir/certs/add_rdm.rel" \
    --lemmas "$dir/certs/add_rdm.lem" --goal-rounds 0 --timeout 1200 \
    --outs x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29,x30,sp \
    > "$report" || { echo "Add proof failed. See $report" >&2; exit 1; }
echo "Checked baseline_add. See $report"
