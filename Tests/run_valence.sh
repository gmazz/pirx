#!/bin/sh
# Tests of the proof search system (docs/search.md). Run from the project
# root after `lake build pirx`.
#
#   Tests/run_valence.sh         test programs, the three short drivers, verify.sh
#   Tests/run_valence.sh --all   also the 23-goal driver (about three minutes)
#
# 1. Tests/valence/accept: test programs, through Tests/run_interp.sh.
# 2. Each driver valence/NAME.px must print exactly Tests/valence/logs/NAME.log.
# 3. Each log of the search (docs/search.md) must pass valence/verify.sh (the
#    Pirx kernel and Lean). The logs of the net drivers (docs/net.md: nets,
#    sups) hold no theorems and are only compared.

PIRX="${PIRX:-.lake/build/bin/pirx}"
export PIRX
fail=0
drivers="tier1 ablation false"
[ "$1" = "--all" ] && drivers="$drivers tiers"

TIME="${TIME:-60}" Tests/run_interp.sh Tests/valence || fail=1

tmp=$(mktemp -d "${TMPDIR:-/tmp}/pirx-valence.XXXXXX") || exit 2
trap 'rm -rf "$tmp"' EXIT
for d in $drivers; do
  if "$PIRX" run "valence/$d.px" > "$tmp/$d.log" 2> "$tmp/$d.err" && cmp -s "$tmp/$d.log" "Tests/valence/logs/$d.log"; then
    echo "driver $d: log as expected"
  else
    echo "FAIL driver $d: log differs from Tests/valence/logs/$d.log"; fail=1
  fi
  valence/verify.sh "Tests/valence/logs/$d.log" || fail=1
done
for d in nets sups; do
  [ -e "valence/$d.px" ] || continue
  if "$PIRX" run "valence/$d.px" > "$tmp/$d.log" 2> "$tmp/$d.err" && cmp -s "$tmp/$d.log" "Tests/valence/logs/$d.log"; then
    echo "driver $d: log as expected"
  else
    echo "FAIL driver $d: log differs from Tests/valence/logs/$d.log"; fail=1
  fi
done
[ "$fail" -eq 0 ] && echo "valence tests: all passed"
exit "$fail"
