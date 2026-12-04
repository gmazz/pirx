#!/bin/sh
# Lean export test runner (docs/export-lean.md). Run from the project root
# after `lake build pirx`; needs `lean` on the path (the pinned toolchain).
#
#   Tests/run_export.sh                  the corpus in Tests/export:
#       accept/NAME.pk   export exits 0, `lean` exits 0 and prints "pirx-export: ok"
#       reject/NAME.pk   export exits 0, `lean` exits non-zero and prints "pirx-export: refused"
#       error/NAME.pk    export exits 1
#   Tests/run_export.sh KIND DIR ...     every .pk file in each DIR, as KIND
#                                        (accept, reject or error)
#
# Cases run in parallel (JOBS, default 8). Prints one line per failure and a
# summary; exits 1 if anything failed.

PIRX="${PIRX:-.lake/build/bin/pirx}"
LEAN="${LEAN:-lean}"
JOBS="${JOBS:-8}"

if [ "$1" = "--one" ]; then
  kind="$2"; src="$3"; tmp="$4"
  out="$tmp/$(printf '%s' "$src" | tr '/' '_').lean"
  "$PIRX" export-lean "$src" > "$out" 2> "$out.err"
  status=$?
  if [ "$kind" = error ]; then
    if [ "$status" -eq 1 ]; then echo "PASS"; else echo "FAIL error $src (export exit $status, expected 1)"; fi
    exit 0
  fi
  if [ "$status" -ne 0 ]; then
    echo "FAIL $kind $src (export exit $status: $(head -1 "$out.err"))"
    exit 0
  fi
  log=$("$LEAN" "$out" 2>&1)
  lstatus=$?
  case "$kind" in
    accept)
      if [ "$lstatus" -eq 0 ] && printf '%s\n' "$log" | grep -q '^pirx-export: ok'; then echo "PASS"
      else echo "FAIL accept $src (lean exit $lstatus: $(printf '%s\n' "$log" | grep -m1 -E 'pirx-export: refused|error' | cut -c1-160))"; fi ;;
    reject)
      if [ "$lstatus" -ne 0 ] && printf '%s\n' "$log" | grep -q '^pirx-export: refused'; then echo "PASS"
      else echo "FAIL reject $src (lean exit $lstatus, expected a refusal: $(printf '%s\n' "$log" | tail -1 | cut -c1-160))"; fi ;;
    *) echo "FAIL $src (unknown kind $kind)" ;;
  esac
  exit 0
fi

if [ ! -x "$PIRX" ]; then
  echo "missing $PIRX (run: lake build pirx)" >&2
  exit 2
fi
if ! command -v "$LEAN" >/dev/null 2>&1; then
  echo "missing $LEAN" >&2
  exit 2
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/pirx-export.XXXXXX") || exit 2
trap 'rm -rf "$tmp"' EXIT
results="$tmp/results"
: > "$results"

run_dir() {
  kind="$1"; dir="$2"
  for src in "$dir"/*.pk; do
    [ -e "$src" ] || continue
    printf '%s\n' "$src"
  done | PIRX="$PIRX" LEAN="$LEAN" xargs -P "$JOBS" -I {} sh "$0" --one "$kind" {} "$tmp" >> "$results"
}

if [ $# -eq 0 ]; then
  run_dir accept Tests/export/accept
  run_dir reject Tests/export/reject
  run_dir error Tests/export/error
else
  kind="$1"; shift
  case "$kind" in accept|reject|error) ;; *) echo "usage: Tests/run_export.sh [accept|reject|error DIR ...]" >&2; exit 2 ;; esac
  for dir in "$@"; do run_dir "$kind" "$dir"; done
fi

pass=$(grep -c '^PASS$' "$results")
fail=$(grep -c '^FAIL' "$results")
grep '^FAIL' "$results" | sort
echo "export tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
