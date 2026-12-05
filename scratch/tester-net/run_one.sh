#!/bin/sh
# run_one.sh FILE.px TMPDIR : run one case, compare with its .out, print PASS/FAIL line
f="$1"; tmp="$2"; b="${f%.px}"; n=$(basename "$b")
timeout 120 "${PIRX:-.lake/build/bin/pirx}" run "$f" > "$tmp/$n.got" 2> "$tmp/$n.err"; s=$?
if [ $s -ne 0 ]; then echo "FAIL $n (exit $s: $(head -1 "$tmp/$n.err" | cut -c1-200))"
elif cmp -s "$tmp/$n.got" "$b.out"; then echo "PASS $n"; else echo "FAIL $n (output differs)"; fi
