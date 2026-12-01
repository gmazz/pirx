#!/bin/sh
# Runs every resolve scratch test. From anywhere:  scratch/resolve-dev/all.sh
#   cases.txt       one-line cases (format in run.sh)
#   files/ok_*.px   must resolve with exit 0 and no warning
#   files/warn_*.px must resolve with exit 0 and a warning
#   files/err_*.px  must fail with exit 1
# files/ are run from a temp copy that also holds modules/ (md/forces.px, ...).
cd /Users/gio/Projects/pirx || exit 1
lake build pirx 2>&1 | grep -v '^✔' | grep -v '^Build completed' 
echo "== cases.txt"
scratch/resolve-dev/run.sh scratch/resolve-dev/cases.txt
echo "== files/"
tmp=$(mktemp -d)
cp -R scratch/resolve-dev/modules/. "$tmp/"
cp scratch/resolve-dev/files/*.px "$tmp/"
ok=0; bad=0
for f in "$tmp"/ok_*.px "$tmp"/warn_*.px "$tmp"/err_*.px; do
  out=$(.lake/build/bin/pirx resolve "$f" 2>&1 >/dev/null); st=$?
  case "$(basename "$f")" in
    ok_*) [ $st -eq 0 ] && [ -z "$out" ] ;;
    warn_*) [ $st -eq 0 ] && printf '%s' "$out" | grep -q ': warning: ' ;;
    err_*) [ $st -eq 1 ] ;;
  esac
  if [ $? -eq 0 ]; then ok=$((ok+1)); else bad=$((bad+1)); echo "FAIL $(basename "$f"): exit $st $out"; fi
done
rm -rf "$tmp"
echo "files ok=$ok fail=$bad"
echo "== existing suites"
Tests/run_pass.sh read | tail -1
Tests/run_pass.sh desugar | tail -1
