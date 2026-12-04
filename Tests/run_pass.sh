#!/bin/sh
# Pass test runner. Run from the project root after `lake build pirx`.
#   Tests/DIR/golden/NAME.px + NAME.tree : output of `pirx PASS` must equal NAME.tree
#   Tests/DIR/accept/NAME.px             : `pirx PASS` must exit 0
#   Tests/DIR/reject/NAME.px             : `pirx PASS` must exit 1
#   Tests/DIR/warn/NAME.px               : `pirx PASS` must exit 0 and print a warning
# golden and accept cases must print no warning. Only *.px files directly in
# these directories are cases; helper modules live in subdirectories.
# Prints one line per failure and a summary; exits 1 if anything failed.

# Usage: Tests/run_pass.sh PASS   (PASS is a pirx subcommand: read, desugar, resolve, kernel, elab; or `shelf`)
# The Lean export has its own runner, Tests/run_export.sh, and the interpreter
# has Tests/run_interp.sh.
PASS="${1:?usage: Tests/run_pass.sh PASS}"
PIRX="${PIRX:-.lake/build/bin/pirx}"
case "$PASS" in read) ROOT="Tests/reader" ;; *) ROOT="Tests/$PASS" ;; esac
# Kernel cases are .pk files (docs/kernel-format.md); every other pass reads .px.
case "$PASS" in kernel) EXT=pk ;; *) EXT=px ;; esac
# `shelf` is the proof-search benchmark (Tests/shelf): kernel files checked by `pirx kernel`.
case "$PASS" in shelf) PASS=kernel; EXT=pk; LABEL=shelf ;; *) LABEL="$PASS" ;; esac
pass=0
fail=0

if [ ! -x "$PIRX" ]; then
  echo "missing $PIRX (run: lake build pirx)" >&2
  exit 2
fi

for src in "$ROOT"/golden*/*."$EXT"; do
  [ -e "$src" ] || continue
  want="${src%.*}.tree"
  got=$("$PIRX" "$PASS" "$src" 2>&1)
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

for src in "$ROOT"/accept*/*."$EXT"; do
  [ -e "$src" ] || continue
  if out=$("$PIRX" "$PASS" "$src" 2>&1) && ! printf '%s\n' "$out" | grep -q ': warning: '; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL accept $src"
    printf '  %s\n' "$(printf '%s\n' "$out" | head -2)"
  fi
done

for src in "$ROOT"/reject*/*."$EXT"; do
  [ -e "$src" ] || continue
  "$PIRX" "$PASS" "$src" >/dev/null 2>&1
  if [ $? -eq 1 ]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL reject $src (expected exit status 1)"
  fi
done

for src in "$ROOT"/warn/*."$EXT"; do
  [ -e "$src" ] || continue
  if out=$("$PIRX" "$PASS" "$src" 2>&1) && printf '%s\n' "$out" | grep -q ': warning: '; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL warn $src (expected exit status 0 and a warning)"
  fi
done

echo "$LABEL tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
