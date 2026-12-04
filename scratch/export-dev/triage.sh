#!/bin/sh
# For each .pk file in the given directories: the Pirx kernel's verdict (and
# error position) next to the export status and Lean's verdict (and refused
# command). Run from the worktree root after `lake build pirx`.
#   scratch/export-dev/triage.sh DIR ...   > table
PIRX=.lake/build/bin/pirx
tmp=$(mktemp -d "${TMPDIR:-/tmp}/pirx-triage.XXXXXX")
one() {
  f="$1"; tmp="$2"
  out="$tmp/$(printf '%s' "$f" | tr '/' '_').lean"
  kerr=$($PIRX kernel "$f" 2>&1 >/dev/null | head -1)
  if [ -z "$kerr" ]; then k="ok"; else k="err@$(printf '%s' "$kerr" | sed -E 's/^[^:]*:([0-9]+):([0-9]+):.*/\1:\2/')"; fi
  $PIRX export-lean "$f" > "$out" 2> "$out.err"
  es=$?
  if [ $es -ne 0 ]; then
    printf '%s\tkernel=%s\texport=%s\t%s\n' "$f" "$k" "$es" "$(head -1 "$out.err" | sed -E 's/^[^ ]* error: //')"
    return
  fi
  log=$(lean "$out" 2>&1)
  ls=$?
  if [ $ls -eq 0 ]; then l="ok"; else
    r=$(printf '%s\n' "$log" | grep -m1 'pirx-export: refused' | sed 's/pirx-export: refused //')
    if [ -z "$r" ]; then r="SCRIPT-ERROR $(printf '%s\n' "$log" | head -2 | tr '\n' ' ' | cut -c1-200)"; fi
    l="refused $r"
  fi
  printf '%s\tkernel=%s\tlean=%s\n' "$f" "$k" "$l"
}
for d in "$@"; do
  for f in "$d"/*.pk; do
    [ -e "$f" ] || continue
    one "$f" "$tmp" &
    while [ "$(jobs -r | wc -l)" -ge 8 ]; do sleep 0.1; done
  done
done
wait
rm -rf "$tmp"
