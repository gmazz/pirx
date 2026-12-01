#!/bin/sh
# Runs every desugar scratch test. From anywhere:
#   scratch/desugar-dev/all.sh
cd /Users/gio/Projects/pirx || exit 1
lake build pirx 2>&1 | grep -v '^✔' || exit 1
echo "== cases.txt"
scratch/desugar-dev/run.sh scratch/desugar-dev/cases.txt
echo "== spec blocks (must desugar without error)"
ok=0; bad=0
for f in scratch/reader-dev/spec/*.px; do
  if .lake/build/bin/pirx desugar "$f" > /dev/null 2>&1; then ok=$((ok+1)); else bad=$((bad+1)); echo "ERROR: $f"; .lake/build/bin/pirx desugar "$f" 2>&1 | tail -1; fi
done
echo "spec ok=$ok error=$bad"
echo "== check.lean (positions, no paren, idempotence)"
lake env lean --run scratch/desugar-dev/check.lean | grep -v '^(@'
