#!/usr/bin/env bash
# The typed checker's results as hints to Rust inference (docs/typed/relational.md, "Typed hints"):
# for each pair in tests/typed-hints, `cert infer` with the typed exports (`--left-typed`,
# `--right-typed`, the entry states drawn to meet the signatures) proposes a certificate; the
# pairs marked NEEDS are rejected without them (the property the pair is there for).
# No Lean job. Exit 1 on any failure. Budget per call: REL_CASE_SECS (default 60).
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
REL=$ROOT/target/release/nocompiler-rel
TY=$ROOT/target/release/nocompiler-typed
(cd "$ROOT" && cargo build --release -q -p nocompiler-rel -p nocompiler-typed) || exit 2
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
CASE=${REL_CASE_SECS:-60}
D=$ROOT/crates/nocompiler-rel/tests/typed-hints
ok=0
bad=0
fail() { bad=$((bad + 1)); echo "FAIL $*"; }

# NAME LEFT RIGHT NEEDS(1: rejected untyped) [RATIO: the loop ratio the trip counts predict]
pair() {
    local name=$1 l=$2 r=$3 needs=$4 ratio=${5:-} sides=() specs=()
    for s in L:"$l" R:"$r"; do
        local tag=${s%%:*} f=${s#*:}
        local fn
        fn=$(basename "$f" .s)
        local spec
        if ! spec=$("$REL" dev link "$D/$f" "$TMP" "$name$tag" 2> "$TMP/err"); then
            fail "$name: link $f: $(tail -1 "$TMP/err")"; return
        fi
        if ! "$TY" check "$TMP/$name$tag.s" --image "$TMP/$name$tag.elf" \
            --export-json "$TMP/$name$tag.json" > "$TMP/err" 2>&1; then
            fail "$name: typed check $f: $(tail -1 "$TMP/err")"; return
        fi
        sides+=("$spec")
        specs+=("$TMP/$name$tag.json:$fn")
    done
    local base=(cert infer --left "${sides[0]}" --right "${sides[1]}" --zone 0 --no-buffer-facts)
    if ! REL_DEBUG=1 timeout "$CASE" "$REL" "${base[@]}" --left-typed "${specs[0]}" \
        --right-typed "${specs[1]}" > "$TMP/typed" 2> "$TMP/err"; then
        fail "$name: no candidate with the typed exports: $(grep -v '^[a-z]' "$TMP/err" | tail -1)"
        return
    fi
    if [ -n "$ratio" ] && ! grep -q "^typed ratio hints .*, $ratio)" "$TMP/err"; then
        fail "$name: trip counts do not predict $ratio: $(grep '^typed ratio' "$TMP/err")"; return
    fi
    if [ "$needs" = 1 ] && timeout "$CASE" "$REL" "${base[@]}" > /dev/null 2>&1; then
        fail "$name: proposes a candidate without the typed exports (the pair no longer tests them)"
        return
    fi
    ok=$((ok + 1))
}

pair sumrel sumrel_l.s sumrel_r.s 1
pair unroll unroll_l.s unroll_r.s 0 "2, 1"

echo "typed-hints: $ok ok, $bad failed"
[ $bad = 0 ]
