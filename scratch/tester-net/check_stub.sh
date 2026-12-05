#!/bin/sh
# Elaborate and run every lower_ case against the stub modules; flag runtime errors and
# "PARSE ERROR" / "LOAD ERROR" markers (a term or environment the kernel refused).
cd "$(dirname "$0")/../.." || exit 2
for f in scratch/tester-net/cases/${1:-lower_}*.px scratch/tester-net/cases_ambiguous/*.px; do echo "$f"; done | xargs -P 8 -n1 sh scratch/tester-net/stub_one.sh
echo finished
