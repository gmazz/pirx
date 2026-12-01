#!/bin/sh
# usage: probe.sh MODE FILE -- splits FILE into chunks separated by blank lines
# and runs `pirx MODE` on each chunk separately, printing source and result.
bin=/Users/gio/Projects/pirx/.lake/build/bin/pirx
mode=$1; file=$2
tmp=$(mktemp -d)
awk -v d="$tmp" 'BEGIN{n=1} /^$/{n++; next} {print > (d "/c" sprintf("%03d", n) ".px")}' "$file"
for c in "$tmp"/c*.px; do
  echo "== $(head -1 "$c")"
  "$bin" "$mode" "$c" 2>&1 | sed "s|$c|chunk|"
done
rm -rf "$tmp"
