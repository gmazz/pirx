#!/bin/sh
# usage: runref.sh PREFIX  -- run the tests PREFIX*.px against the tester's reference lib (ref/lib); report diffs
A=/Users/gio/Projects/pirx/Tests/valence-r6/accept
R=/Users/gio/Projects/pirx/scratch/tester-valence/ref
P=/Users/gio/Projects/pirx/scratch/bin/pirx-stable
cd $R
ok=0; bad=0
for f in $A/${1}*.px; do
  b=$(basename $f .px)
  cp $f $R/$b.px
  perl -e 'alarm shift; exec @ARGV' 20 $P run --steps 300000000 $R/$b.px > $R/$b.got 2> $R/$b.err
  rc=$?
  if [ $rc -eq 0 ] && cmp -s $R/$b.got $A/$b.out; then ok=$((ok+1)); rm -f $R/$b.px $R/$b.got $R/$b.err; else bad=$((bad+1)); echo "DIFF $b (rc=$rc): $(head -c 300 $R/$b.err)"; fi
done
echo "ref run: ok=$ok bad=$bad"
