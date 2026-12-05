#!/bin/sh
out=$(timeout 120 .lake/build/bin/pirx run "$1" 2>&1); s=$?
if [ $s -ne 0 ] || echo "$out" | grep -q "ERROR"; then echo "BAD $1 ($s) $(echo "$out" | head -2 | cut -c1-200)"; fi
