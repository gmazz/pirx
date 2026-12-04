#!/bin/sh
# Export one .pk file and run lean on it: scratch/export-dev/run1.sh FILE.pk
# Prints the export status, the lean output and the lean status.
ROOT=/Users/gio/Projects/pirx/.claude/worktrees/agent-a4a7ad6fa9e7728e7
f="$1"
out="${f%.pk}.lean"
"$ROOT/.lake/build/bin/pirx" export-lean "$f" > "$out"
echo "export $?"
[ -s "$out" ] || exit 0
lean "$out"
echo "lean $?"
