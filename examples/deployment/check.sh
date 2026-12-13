#!/usr/bin/env bash
# `nocompiler equiv prove` at level 2 on the linked pairs of build.sh, from the repository root:
#   examples/deployment/check.sh [BIN_DIR]   (default target/release)
# positive: RV64 ET_EXEC (Linux model, no hypothesis) and the dynamically linked AArch64 PIE, by
# symbol and by region of a stripped file; semantic negative: a pair that is not equivalent, and
# the proof module of one pair checked against another file (its binding must fail); in place
# (`--in-place`): the slot replacement passes, a change to the data, the other code or the entry
# outside the slot is rejected, and with two functions (`--function add3,dbl`) a change between them; out of place (`--patched`): the candidate in unused text and in a
# new segment, and a byte changed outside the placement's zone rejected.
set -uo pipefail
bin=${1:-target/release}
dir=examples/deployment
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
fail=0
expect() { # STATUS NAME ARGS...
    local want=$1 name=$2; shift 2
    local out status
    out=$("$bin/nocompiler" equiv prove "$@" --scope region --keep "$work/$name" 2>/dev/null | tail -1)
    status=$(printf '%s' "$out" | sed -n 's/.*"status":"\([^"]*\)".*/\1/p')
    if [[ "$status" == "$want" ]]; then echo "ok   $name: $status"; else echo "FAIL $name: $status (want $want)"; fail=1; fi
}
expect proved rv64-exec "$dir/rv64-add3_l.elf:add3" "$dir/rv64-add3_r.elf:add3"
expect proved a64-pie "$dir/a64-pie-sum.elf:sum" "$dir/a64-pie-sum_idx.elf:sum"
expect proved a64-pie-region "$dir/a64-pie-sum.elf:sum" "$dir/a64-pie-sum_idx-stripped.elf:0x1258:0x1288"
expect not-established rv64-wrong "$dir/rv64-add3_l.elf:add3" "$dir/rv64-add3_wrong.elf:add3"
expect not-established a64-pie-wrong "$dir/a64-pie-sum.elf:sum" "$dir/a64-pie-sum_wrong.elf:sum"
# a switch through a jump table: the table facts come from the file (lbu/lb pre), br splits by value
expect proved a64-switch "$dir/a64-switch_l.elf:f" "$dir/a64-switch_r.elf:f"
expect not-established a64-switch-wrong "$dir/a64-switch_l.elf:f" "$dir/a64-switch_wrong.elf:f"
for v in r rodata code entry; do
    want=not-established; [[ $v == r ]] && want=proved
    expect $want in-place-$v "$dir/rv64-inplace_l.elf:add3" "$dir/rv64-inplace_$v.elf:add3" --in-place
done
expect proved a64-in-place-r "$dir/a64-inplace_l.elf:add3" "$dir/a64-inplace_r.elf:add3" --in-place
expect not-established a64-in-place-rodata "$dir/a64-inplace_l.elf:add3" "$dir/a64-inplace_rodata.elf:add3" --in-place
expect proved a64-so-in-place-r "$dir/a64-inplace_l.so:add3" "$dir/a64-inplace_r.so:add3" --in-place
# Thumb-2 ELF32 firmware (EM_ARM ET_EXEC): the file images compared outside the slot
expect proved thumb-in-place-r "$dir/thumb-inplace_l.elf:add3" "$dir/thumb-inplace_r.elf:add3" --in-place
expect not-established thumb-in-place-rodata "$dir/thumb-inplace_l.elf:add3" "$dir/thumb-inplace_rodata.elf:add3" --in-place
expect not-established a64-so-in-place-rodata "$dir/a64-inplace_l.so:add3" "$dir/a64-inplace_rodata.so:add3" --in-place
# several functions in place: add3 and dbl replaced (accept), and mid between them changed (reject)
expect proved a64-so-in-place-2 "$dir/a64-inplace2_l.so" "$dir/a64-inplace2_r.so" --function add3,dbl --in-place
expect not-established a64-so-in-place-2-mid "$dir/a64-inplace2_l.so" "$dir/a64-inplace2_mid.so" --function add3,dbl --in-place
expect proved a64-in-place-2 "$dir/a64-inplace2_l.elf" "$dir/a64-inplace2_r.elf" --function add3,dbl --in-place
# out of place (`--patched`): the 12-byte candidate for the 8-byte add3 in the 64 zero bytes of
# unused text, and in a new segment (the PT_NOTE turned into a PT_LOAD)
expect proved placed-unused "$dir/a64-placed_l.so:add3" "$dir/a64_placed_cand.s" --patched "$work/placed-unused.so"
expect proved placed-segment "$dir/a64-placed_l.so:add3" "$dir/a64_placed_cand.s" --patched "$work/placed-segment.so" --new-segment
# a region of sum3 out of place: its exit goes back to the original's code after the region; a
# candidate that exits past it (skipping the doubling) is rejected
expect proved placed-region "$dir/a64-region_l.so:0x1298:0x12a0" "$dir/a64_region_cand.s" --patched "$work/placed-region.so" --new-segment --cert "$dir/a64_region.rel"
expect not-established placed-region-wrong "$dir/a64-region_l.so:0x1298:0x12a0" "$dir/a64_region_wrong.s" --patched "$work/placed-region-wrong.so" --new-segment --cert "$dir/a64_region.rel"
# a byte changed outside the zone (k, in .rodata) must fail `outside_zone` (sameOutsideZ)
tamper() { # NAME
    local name=$1 so="$work/$1.so"
    if [[ ! -f "$work/$name/Deployed.lean" ]]; then echo "FAIL $name-tampered: no module"; fail=1; return; fi
    local off
    off=$(readelf -SW "$so" | sed -n 's/.*\.rodata *PROGBITS *[0-9a-f]* \([0-9a-f]*\) .*/\1/p')
    cp "$so" "$work/$name-bad.so"
    printf '\x2b' | dd of="$work/$name-bad.so" bs=1 seek=$((16#$off)) conv=notrunc status=none
    sed "s#$so\"#$work/$name-bad.so\"#" "$work/$name/Deployed.lean" > "$work/$name-tampered.lean"
    local out
    out=$(cd lean && ${LAKE:-lake} env lean "$work/$name-tampered.lean" 2>&1)
    local line
    line=$(grep -n "sameOutsideZ_sound" "$work/$name-tampered.lean" | cut -d: -f1)
    if grep -q "tampered.lean:$line:.*error" <<<"$out" && [[ $(grep -c ": error" <<<"$out") == 1 ]]; then
        echo "ok   $name-tampered: rejected by outside_zone"
    else
        echo "FAIL $name-tampered:"; head -5 <<<"$out"; fail=1
    fi
}
tamper placed-unused
tamper placed-segment
# the proof for one file must fail on another: a module with its left file replaced must fail at
# the binding (`boundL`: `decide` proves `rvBind imgL … codeL = true` false)
swap() { # NAME FROM TO
    local name=$1 from=$2 to=$3
    if [[ ! -f "$work/$name/Deployed.lean" ]]; then echo "FAIL $name-other-file: no module"; fail=1; return; fi
    sed "s#$from\"#$to\"#" "$work/$name/Deployed.lean" > "$work/$name-swapped.lean"
    local out
    out=$(cd lean && ${LAKE:-lake} env lean "$work/$name-swapped.lean" 2>&1)
    if grep -q "rvBind imgL" <<<"$out" && grep -q "is false" <<<"$out"; then
        echo "ok   $name-other-file: rejected at the binding"
    else
        echo "FAIL $name-other-file:"; head -5 <<<"$out"; fail=1
    fi
}
swap rv64-exec rv64-add3_l.elf rv64-add3_wrong.elf
swap a64-pie a64-pie-sum.elf a64-pie-sum_wrong.elf
exit $fail
