#!/bin/sh
# usage: check_all.sh [PREFIX]   compile check (pirx elab) of PREFIX*.px against the stubs
cd /Users/gio/Projects/pirx/Tests/valence-r6/accept
fail=0; n=0
for f in ${1}*.px; do
  n=$((n+1))
  out=$(../../../scratch/bin/pirx-stable elab $f 2>&1 >/dev/null); rc=$?
  if [ $rc -ne 0 ]; then echo "FAIL $f: $(echo "$out" | head -2 | tr '\n' ' ' | cut -c1-300)"; fail=$((fail+1)); fi
done
echo "checked=$n fails=$fail"
