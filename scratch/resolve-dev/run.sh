#!/bin/sh
# usage: run.sh FILE  -- each line: source ⟹ expected
# In the source, ↵ stands for a line break and ⇥ for two spaces of indentation.
# Expected:
#   OK            exit 0 and no warning
#   WARN text     exit 0 and a warning containing text
#   STDERR text   exit 1 and standard error contains text
#   ERROR text    exit 1 and an error containing text ("ERROR@L:C text" also checks the position)
#   ALL t1 ⏎ t2   all printed trees, joined by " ⏎ "
#   anything else the LAST printed tree, exit 0, no warning
# The case file is written as t.px in a temp dir that also holds the helper
# modules of scratch/resolve-dev/modules (so `use md.forces` works).
# Lines starting with # and empty lines are skipped.
bin=/Users/gio/Projects/pirx/.lake/build/bin/pirx
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
cp -R "$here/modules/." "$tmp/" 2>/dev/null
pass=0; fail=0
while IFS="$(printf '\t')" read -r src exp; do
  [ -z "$src" ] && continue
  case "$src" in \#*) continue ;; esac
  printf '%s\n' "$src" | perl -CSD -pe 's/\x{21b5}/\n/g; s/\x{21e5}/  /g' > "$tmp/t.px"
  out=$("$bin" resolve "$tmp/t.px" 2>"$tmp/err"); st=$?
  err=$(cat "$tmp/err")
  bad() { fail=$((fail+1)); printf 'FAIL: %s\n  want %s\n  got  (exit %s) %s\n       %s\n' "$src" "$exp" "$st" "$(printf '%s' "$out" | tail -1)" "$err"; }
  case "$exp" in
    OK)
      if [ $st -eq 0 ] && ! printf '%s' "$err" | grep -q 'warning'; then pass=$((pass+1)); else bad; fi ;;
    WARN*)
      want=${exp#WARN }
      if [ $st -eq 0 ] && printf '%s' "$err" | grep -q ': warning: ' && printf '%s' "$err" | grep -qF -- "$want"; then pass=$((pass+1)); else bad; fi ;;
    ERROR*)
      want=${exp#ERROR}
      case "$want" in
        @*) loc=${want%% *}; loc=${loc#@}; want=${want#* } ;;
        *) loc=""; want=${want# } ;;
      esac
      if [ $st -eq 1 ] && printf '%s' "$err" | grep -qF -- "t.px:$loc" && printf '%s' "$err" | grep -qF -- "$want"; then pass=$((pass+1)); else bad; fi ;;
    STDERR*)
      want=${exp#STDERR }
      if [ $st -eq 1 ] && printf "%s" "$err" | grep -qF -- "$want"; then pass=$((pass+1)); else bad; fi ;;
    ALL\ *)
      want=${exp#ALL }
      got=$(printf '%s\n' "$out" | awk 'NR>1{printf " ⏎ "} {printf "%s", $0}')
      if [ $st -eq 0 ] && [ -z "$err" ] && [ "$got" = "$want" ]; then pass=$((pass+1)); else bad; fi ;;
    *)
      got=$(printf '%s\n' "$out" | tail -1)
      if [ $st -eq 0 ] && [ -z "$err" ] && [ "$got" = "$exp" ]; then pass=$((pass+1)); else bad; fi ;;
  esac
done <<EOF
$(perl -pe 's/ \xe2\x9f\xb9 /\t/' "$1")
EOF
rm -rf "$tmp"
echo "pass=$pass fail=$fail"
