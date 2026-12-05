#!/bin/sh
# Check the theorems of a Valence log through the Pirx kernel and Lean
# (docs/search.md, "Drivers"). Run from the project root:
#
#   valence/verify.sh LOG
#
# Takes the text after "  theorem " on each such line of LOG, puts
# valence/lib/seed.pk before them, runs `pirx kernel` on the result, then
# `pirx export-lean` and Lean (`lake env lean`) on the script that gives.
# PIRX names the compiler (default .lake/build/bin/pirx). Prints one line;
# exits 0 only when both the kernel and Lean accept everything.

PIRX="${PIRX:-.lake/build/bin/pirx}"
SEED=valence/lib/seed.pk

if [ $# -ne 1 ] || [ ! -f "$1" ]; then
  echo "usage: valence/verify.sh LOG" >&2
  exit 2
fi
log="$1"

base="${TMPDIR:-/tmp}"
tmp=$(mktemp -d "${base%/}/valence-verify.XXXXXX") || exit 2
trap 'rm -rf "$tmp"' EXIT

theorems="$tmp/theorems"
sed -n 's/^  theorem //p' "$log" > "$theorems"
count=$(grep -c . "$theorems")
{ cat "$SEED"; echo; cat "$theorems"; } > "$tmp/all.pk"

if ! "$PIRX" kernel "$tmp/all.pk" > "$tmp/kernel.out" 2> "$tmp/kernel.err"; then
  echo "$log: $count theorems: pirx kernel refused: $(head -1 "$tmp/kernel.err")"
  exit 1
fi
if ! "$PIRX" export-lean "$tmp/all.pk" > "$tmp/all.lean" 2> "$tmp/export.err"; then
  echo "$log: $count theorems: pirx kernel ok; export-lean failed: $(head -1 "$tmp/export.err")"
  exit 1
fi
lean_out=$(lake env lean "$tmp/all.lean" 2>&1)
status=$?
ok=$(printf '%s\n' "$lean_out" | grep '^pirx-export: ok')
if [ "$status" -ne 0 ] || [ -z "$ok" ]; then
  echo "$log: $count theorems: pirx kernel ok; Lean refused: $(printf '%s\n' "$lean_out" | grep -m1 -E 'pirx-export: refused|error' | cut -c1-200)"
  exit 1
fi
echo "$log: $count theorems after the seed: pirx kernel ok, Lean ok ($ok)"
exit 0
