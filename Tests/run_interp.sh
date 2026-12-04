#!/bin/sh
# Interpreter test runner (docs/run.md). Run from the project root after
# `lake build pirx`.
#
#   Tests/run_interp.sh          the corpus in Tests/run
#   Tests/run_interp.sh DIR ...  the same three directories under each DIR:
#       accept/NAME.px + NAME.out   `pirx run` exits 0 and prints exactly NAME.out
#       reject/NAME.px              `pirx run` exits 1
#       limit/NAME.px               `pirx run --steps 1000000` exits 3
#
# Each case gets TIME seconds (default 20); cases run in parallel (JOBS,
# default 8). Prints one line per failure and a summary; exits 1 if anything
# failed.

PIRX="${PIRX:-.lake/build/bin/pirx}"
JOBS="${JOBS:-8}"
TIME="${TIME:-20}"

if [ "$1" = "--one" ]; then
  kind="$2"; src="$3"; tmp="$4"
  out="$tmp/$(printf '%s' "$src" | tr '/' '_').out"
  case "$kind" in
    accept)
      want="${src%.px}.out"
      if [ ! -e "$want" ]; then echo "FAIL accept $src (missing ${want##*/})"; exit 0; fi
      perl -e 'alarm shift; exec @ARGV' "$TIME" "$PIRX" run "$src" > "$out" 2> "$out.err"
      status=$?
      if [ "$status" -eq 0 ] && cmp -s "$out" "$want"; then echo "PASS"
      elif [ "$status" -eq 142 ]; then echo "FAIL accept $src (no result after $TIME seconds)"
      elif [ "$status" -ne 0 ]; then echo "FAIL accept $src (exit $status: $(head -1 "$out.err" | cut -c1-160))"
      else echo "FAIL accept $src (want: $(head -c 120 "$want" | head -1) | got: $(head -c 120 "$out" | head -1))"; fi ;;
    reject)
      perl -e 'alarm shift; exec @ARGV' "$TIME" "$PIRX" run "$src" > "$out" 2> "$out.err"
      status=$?
      if [ "$status" -eq 1 ]; then echo "PASS"; else echo "FAIL reject $src (exit $status, expected 1)"; fi ;;
    limit)
      perl -e 'alarm shift; exec @ARGV' "$TIME" "$PIRX" run --steps 1000000 "$src" > "$out" 2> "$out.err"
      status=$?
      if [ "$status" -eq 3 ]; then echo "PASS"; else echo "FAIL limit $src (exit $status, expected 3)"; fi ;;
    *) echo "FAIL $src (unknown kind $kind)" ;;
  esac
  exit 0
fi

if [ ! -x "$PIRX" ]; then
  echo "missing $PIRX (run: lake build pirx)" >&2
  exit 2
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/pirx-run.XXXXXX") || exit 2
trap 'rm -rf "$tmp"' EXIT
results="$tmp/results"
: > "$results"

run_dir() {
  kind="$1"; dir="$2"
  for src in "$dir"/*.px; do
    [ -e "$src" ] || continue
    printf '%s\n' "$src"
  done | PIRX="$PIRX" TIME="$TIME" xargs -P "$JOBS" -I {} sh "$0" --one "$kind" {} "$tmp" >> "$results"
}

[ $# -eq 0 ] && set -- Tests/run
for root in "$@"; do
  run_dir accept "$root/accept"
  run_dir reject "$root/reject"
  run_dir limit "$root/limit"
done

pass=$(grep -c '^PASS$' "$results")
fail=$(grep -c '^FAIL' "$results")
grep '^FAIL' "$results" | sort
echo "run tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
