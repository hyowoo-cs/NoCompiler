#!/usr/bin/env bash
# Run after prove-all.sh on an AArch64 Linux host. Compare deployed images.
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
: "${CPU:=4}"
: "${RUNS:=5}"
images=$(mktemp -d "$WORK/native-images.XXXXXXXX")
trap 'rm -rf "$images"' EXIT

# prove-all.sh mixes diagnostics and one CLI JSON report in each log.
# Check private copies so rebuilding a library cannot change the timed bytes.
verify_pair() {
    local variant=$1 symbol=$2 prefix="$WORK/$1/$2.prove" pair="$images/$1-$2"
    [[ -f $prefix.status && $(<"$prefix.status") == 0 ]] || return 1
    mkdir "$pair" || return 1
    cp "$WORK/$variant/$(library "$symbol").so" "$pair/original.so" || return 1
    cp "$WORK/$variant/$symbol.so" "$pair/patched.so" || return 1
    local left right
    left=$(sha256sum < "$pair/original.so") || return 1
    right=$(sha256sum < "$pair/patched.so") || return 1
    grep '^{' "$prefix.log" | jq -se --arg symbol "$symbol" \
        --arg left "${left%% *}" --arg right "${right%% *}" '
        length == 1 and (.[0] |
            .status == "proved" and .level == "L2" and .scope == "function" and
            .theorem == "RelCheck.deployed_equiv" and
            .outside_zone.theorem == "RelCheck.outside_zone" and
            (.level1.left | endswith(":" + $symbol)) and
            .images.left.sha256 == $left and .images.right.sha256 == $right)
        ' >/dev/null
}

verified=()
for variant in $VARIANTS; do
    for symbol in $(kernels "$variant"); do
        if [[ -n ${SYMBOLS:-} && " $SYMBOLS " != *" $symbol "* ]]; then continue; fi
        verify_pair "$variant" "$symbol" || {
            echo "$variant $symbol: missing, failed or mismatched proof" >&2
            exit 1
        }
        verified+=("$variant/$symbol")
    done
done
"${CC:-cc}" -O3 -Wall -Wextra -Werror harness/measure.c -ldl -lm -o "$WORK/measure"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror harness/native.cpp -ldl -o "$WORK/native"
for item in "${verified[@]}"; do
    variant=${item%/*}
    symbol=${item#*/}
    pair="$images/$variant-$symbol"
    args=("$pair/original.so" "$pair/patched.so" "$symbol")
    echo "$variant $symbol"
    taskset -c "$CPU" "$WORK/measure" "${args[@]}" 0
    for ((i=0; i<RUNS; ++i)); do
        taskset -c "$CPU" "$WORK/native" "${args[@]}"
    done
done
