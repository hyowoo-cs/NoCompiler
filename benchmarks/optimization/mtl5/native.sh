#!/usr/bin/env bash
# Run after prove-all.sh on an AArch64 Linux host. Compare deployed images.
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
: "${CPU:=4}"
: "${RUNS:=5}"
"${CC:-cc}" -O3 -Wall -Wextra -Werror harness/measure.c -ldl -lm -o "$WORK/measure"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror harness/native.cpp -ldl -o "$WORK/native"
for variant in $VARIANTS; do
    for symbol in $(kernels "$variant"); do
        if [[ -n ${SYMBOLS:-} && " $SYMBOLS " != *" $symbol "* ]]; then continue; fi
        args=("$WORK/$variant/$(library "$symbol").so" "$WORK/$variant/$symbol.so" "$symbol")
        echo "$variant $symbol"
        taskset -c "$CPU" "$WORK/measure" "${args[@]}" 0
        for ((i=0; i<RUNS; ++i)); do
            taskset -c "$CPU" "$WORK/native" "${args[@]}"
        done
    done
done
