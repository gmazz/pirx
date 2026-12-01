#!/bin/sh
# usage: run.sh FILE  -- each line: source<TAB>expected
# In the source, the character ↵ stands for a line break.
# The expected value is compared with the LAST tree printed by `pirx desugar`
# (so a case may start with `var` declarations), or, if it starts with "ALL ",
# with all printed trees joined by " ⏎ ".
# "ERROR" passes when desugar reports an error; "ERROR text" also requires the
# message to contain "text"; "ERROR@L:C text" also checks the position.
# Source and expected may also be separated by " ⟹ " instead of a tab.
# Lines starting with # and empty lines are skipped.
bin=/Users/gio/Projects/pirx/.lake/build/bin/pirx
tmp=$(mktemp -d)
pass=0; fail=0
while IFS="$(printf '\t')" read -r src exp; do
  [ -z "$src" ] && continue
  case "$src" in \#*) continue ;; esac
  printf '%s\n' "$src" | perl -pe 's/\xe2\x86\xb5/\n/g' > "$tmp/t.px"
  out=$("$bin" desugar "$tmp/t.px" 2>&1); st=$?
  case "$exp" in
    ERROR*)
      want=${exp#ERROR}
      case "$want" in
        @*) loc=${want%% *}; loc=${loc#@}; want=${want#* } ;;
        *) loc=""; want=${want# } ;;
      esac
      if [ $st -eq 1 ] && printf '%s' "$out" | grep -qF -- "t.px:$loc" && printf '%s' "$out" | grep -qF -- "$want"; then
        pass=$((pass+1))
      else
        fail=$((fail+1)); printf 'FAIL: %s\n  want %s\n  got  %s\n' "$src" "$exp" "$out"
      fi ;;
    ALL\ *)
      want=${exp#ALL }
      got=$(printf '%s\n' "$out" | awk 'NR>1{printf " ⏎ "} {printf "%s", $0}')
      if [ $st -eq 0 ] && [ "$got" = "$want" ]; then pass=$((pass+1)); else fail=$((fail+1)); printf 'FAIL: %s\n  want %s\n  got  %s\n' "$src" "$want" "$got"; fi ;;
    *)
      got=$(printf '%s\n' "$out" | tail -1)
      if [ $st -eq 0 ] && [ "$got" = "$exp" ]; then pass=$((pass+1)); else fail=$((fail+1)); printf 'FAIL: %s\n  want %s\n  got  %s\n' "$src" "$exp" "$out"; fi ;;
  esac
done <<EOF
$(perl -pe 's/ \xe2\x9f\xb9 /\t/' "$1")
EOF
rm -rf "$tmp"
echo "pass=$pass fail=$fail"
