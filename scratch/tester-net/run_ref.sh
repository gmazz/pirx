#!/bin/sh
cd "$(dirname "$0")/../.." || exit 2
dir=scratch/tester-net/${2:-cases}
tmp=$(mktemp -d)
for f in $dir/${1:-}*.px; do echo "$f"; done | xargs -P 8 -I@ sh scratch/tester-net/run_one.sh @ "$tmp" > "$tmp/summary"
grep FAIL "$tmp/summary" | sort
echo "pass $(grep -c PASS "$tmp/summary") fail $(grep -c FAIL "$tmp/summary")"
rm -rf "$tmp"
