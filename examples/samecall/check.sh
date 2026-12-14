#!/usr/bin/env bash
# Same-callee calls (`same`, `frame`; Rel/Checker/Gen/SameCall.lean), from the repository root:
#   examples/samecall/check.sh [BIN_DIR]   (default target/release)
# r: proved, for every callee transformer of the class CallT with the named call site's frame kept
# (the theorem's hypothesis, listed in the report); w: rejected; r without the `frame` line: rejected
# (after the call the saved x30 is unknown, so f's return is not the entry's).
# rec_r: proved by induction on the nesting depth of f's calls of itself (`self`, through the stub fs),
# with the selfCall and frame hypotheses in the report; rec_w: rejected.
set -uo pipefail
bin=${1:-target/release}
dir=examples/samecall
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
fail=0
expect() { # proved|reject NAME ARGS...: the status `proved`, or the checker's verdict `reject`
    local want=$1 name=$2; shift 2
    local out status
    out=$("$bin/nocompiler" equiv prove "$@" --strategy path --infer rust --keep "$work/$name" 2>/dev/null | tail -1)
    if [[ "$want" == proved ]]; then
        status=$(printf '%s' "$out" | sed -n 's/.*"status":"\([^"]*\)".*/\1/p')
    else
        status=$(printf '%s' "$out" | sed -n 's/.*"verdict":"\([^"]*\)".*/\1/p')
    fi
    if [[ "$status" == "$want" ]]; then echo "ok   $name: $status"; else echo "FAIL $name: $status (want $want)"; fail=1; fi
    if [[ "$name" == same-call ]] && ! printf '%s' "$out" | grep -q '"frame@0x10018"'; then
        echo "FAIL $name: the frame hypothesis is not in the report"; fail=1
    fi
    if [[ "$name" == self-call ]] && ! printf '%s' "$out" | grep -q '"selfCall"'; then
        echo "FAIL $name: the selfCall hypothesis is not in the report"; fail=1
    fi
}
expect proved same-call "$dir/l.elf:f" "$dir/r.elf:f" --cert "$dir/c.rel"
expect reject same-call-wrong "$dir/l.elf:f" "$dir/w.elf:f" --cert "$dir/c.rel"
expect reject same-call-noframe "$dir/l.elf:f" "$dir/r.elf:f" --cert "$dir/c_noframe.rel"
expect proved self-call "$dir/rec_l.elf:f" "$dir/rec_r.elf:f" --cert "$dir/c_rec.rel"
expect reject self-call-wrong "$dir/rec_l.elf:f" "$dir/rec_w.elf:f" --cert "$dir/c_rec.rel"
exit $fail
