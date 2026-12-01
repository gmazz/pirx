#!/bin/sh
# Reader test runner. Run from the project root after `lake build pirx`.
#   Tests/reader/golden/NAME.px + NAME.tree : output of `pirx read` must equal NAME.tree
#   Tests/reader/accept/NAME.px             : `pirx read` must exit 0
#   Tests/reader/reject/NAME.px             : `pirx read` must exit 1
# Prints one line per failure and a summary; exits 1 if anything failed.

PIRX="${PIRX:-.lake/build/bin/pirx}"
ROOT="Tests/reader"
pass=0
fail=0

if [ ! -x "$PIRX" ]; then
  echo "missing $PIRX (run: lake build pirx)" >&2
  exit 2
fi

for src in "$ROOT"/golden/*.px; do
  [ -e "$src" ] || continue
  want="${src%.px}.tree"
  got=$("$PIRX" read "$src" 2>&1)
  status=$?
  if [ "$status" -eq 0 ] && [ "$got" = "$(cat "$want")" ]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL golden $src"
    printf '  want: %s\n' "$(head -5 "$want")"
    printf '  got (exit %s): %s\n' "$status" "$(printf '%s\n' "$got" | head -5)"
  fi
done

for src in "$ROOT"/accept/*.px; do
  [ -e "$src" ] || continue
  if out=$("$PIRX" read "$src" 2>&1); then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL accept $src"
    printf '  %s\n' "$(printf '%s\n' "$out" | head -2)"
  fi
done

for src in "$ROOT"/reject/*.px; do
  [ -e "$src" ] || continue
  "$PIRX" read "$src" >/dev/null 2>&1
  if [ $? -eq 1 ]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL reject $src (expected exit status 1)"
  fi
done

echo "reader tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
