#!/bin/sh
# usage: run.sh FILE  -- each line: source<TAB>expected tree
# In the source, the character ↵ stands for a line break.
# An expected value "ERROR" passes when the reader reports an error;
# "ERROR text" also requires the message to contain "text".
bin=/Users/gio/Projects/pirx/.lake/build/bin/pirx
tmp=$(mktemp -d)
pass=0; fail=0
while IFS="$(printf '\t')" read -r src exp; do
  [ -z "$src" ] && continue
  printf '%s\n' "$src" | perl -pe 's/\xe2\x86\xb5/\n/g' > "$tmp/t.px"
  got=$("$bin" read "$tmp/t.px" 2>&1); st=$?
  case "$exp" in
    ERROR*)
      want=${exp#ERROR}; want=${want# }
      if [ $st -eq 1 ] && printf '%s' "$got" | grep -q ': error: ' && printf '%s' "$got" | grep -qF -- "$want"; then
        pass=$((pass+1))
      else
        fail=$((fail+1)); printf 'FAIL: %s\n  want %s\n  got  %s\n' "$src" "$exp" "$got"
      fi ;;
    *)
      if [ "$got" = "$exp" ]; then pass=$((pass+1)); else fail=$((fail+1)); printf 'FAIL: %s\n  want %s\n  got  %s\n' "$src" "$exp" "$got"; fi ;;
  esac
done < "$1"
rm -rf "$tmp"
echo "pass=$pass fail=$fail"
