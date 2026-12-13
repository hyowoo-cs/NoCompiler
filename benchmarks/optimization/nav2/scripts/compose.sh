#!/bin/sh
# compose.sh ORIG.s REGION.s FIRST LAST > FULL.s : the original function's .s up to and including the line
# matching FIRST (the region starts after it), the candidate region's body (after its label, ending at its
# exit label), then the original from the line matching LAST (the label at the region's end) on.
set -eu
awk -v first="$3" '{print} index($0, first) { exit }' "$1"
sed -n '/^updateWith[A-Za-z]*_region:/,$p' "$2" | sed '1d'
awk -v last="$4" 'index($0, last) == 1 { p = 1; next } p' "$1"
