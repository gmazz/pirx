#!/bin/sh
cd /Users/gio/Projects/pirx/scratch/tester-valence/ref
cp /Users/gio/Projects/pirx/Tests/valence-r6/accept/$1.px ./$1.px
../../bin/pirx-stable elab $1.px 2>&1 | grep -i "error" | head -5
