#!/bin/sh
# Development tests of `pirx kernel`. Run from the project root after `lake build pirx`.
#   scratch/kernel-dev/run.sh          split cases.txt and run every case
set -u
D=scratch/kernel-dev
PIRX=.lake/build/bin/pirx
python3 "$D/split.py" || exit 2
pass=0; fail=0
for src in "$D"/golden/*.pk; do
  want="${src%.*}.tree"
  got=$("$PIRX" kernel "$src" 2>&1); st=$?
  if [ $st -eq 0 ] && [ "$got" = "$(cat "$want")" ]; then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL golden $src"; echo "  want: $(cat "$want")"; echo "  got ($st): $got" | head -3; fi
done
for src in "$D"/accept/*.pk; do
  if out=$("$PIRX" kernel "$src" 2>&1); then pass=$((pass+1)); else fail=$((fail+1)); echo "FAIL accept $src: $out" | head -2; fi
done
for src in "$D"/reject/*.pk; do
  out=$("$PIRX" kernel "$src" 2>&1); st=$?
  if [ $st -eq 1 ]; then pass=$((pass+1)); [ -n "${VERBOSE:-}" ] && echo "ok $src: $out"; else fail=$((fail+1)); echo "FAIL reject $src (exit $st)"; fi
done
echo "kernel-dev: $pass passed, $fail failed"
[ $fail -eq 0 ]
