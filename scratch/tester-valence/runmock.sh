#!/bin/sh
# run each moves test against its own canned moves.px (validates the test plumbing, not the model)
A=/Users/gio/Projects/pirx/Tests/valence-r6/accept
M=/Users/gio/Projects/pirx/scratch/tester-valence/ref/mock
P=/Users/gio/Projects/pirx/scratch/bin/pirx-stable
ok=0; bad=0
for d in $M/*/; do
  n=$(basename $d)
  cp $A/$n.px $d/$n.px
  perl -e 'alarm shift; exec @ARGV' 30 $P run $d/$n.px > $d/got 2> $d/err
  if cmp -s $d/got $A/$n.out; then ok=$((ok+1)); else bad=$((bad+1)); echo "DIFF $n: $(head -c 200 $d/err)"; diff $d/got $A/$n.out | head -4; fi
done
echo "mock run: ok=$ok bad=$bad"
