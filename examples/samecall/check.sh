#!/usr/bin/env bash
# Same-callee calls (`same`, `frame`; Rel/Checker/Gen/SameCall.lean), from the repository root:
#   examples/samecall/check.sh [BIN_DIR]   (default target/release)
# r: proved, for every callee transformer of the class CallT with the named call site's frame kept
# (the theorem's hypothesis, listed in the report); w: not established; r without the `frame` line: not
# established (after the call the saved x30 is unknown, so f's return is not the entry's).
set -uo pipefail
bin=${1:-target/release}
dir=examples/samecall
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
fail=0
expect() { # STATUS NAME ARGS...
    local want=$1 name=$2; shift 2
    local out status
    out=$("$bin/nocompiler" equiv prove "$@" --strategy path --infer rust --keep "$work/$name" 2>/dev/null | tail -1)
    status=$(printf '%s' "$out" | sed -n 's/.*"status":"\([^"]*\)".*/\1/p')
    if [[ "$status" == "$want" ]]; then echo "ok   $name: $status"; else echo "FAIL $name: $status (want $want)"; fail=1; fi
    if [[ "$name" == same-call ]] && ! printf '%s' "$out" | grep -q '"frame@0x10018"'; then
        echo "FAIL $name: the frame hypothesis is not in the report"; fail=1
    fi
}
expect proved same-call "$dir/l.elf:f" "$dir/r.elf:f" --cert "$dir/c.rel"
expect not-established same-call-wrong "$dir/l.elf:f" "$dir/w.elf:f" --cert "$dir/c.rel"
expect not-established same-call-noframe "$dir/l.elf:f" "$dir/r.elf:f" --cert "$dir/c_noframe.rel"
exit $fail
