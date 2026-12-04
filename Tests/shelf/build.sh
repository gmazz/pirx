#!/bin/sh
# Rebuilds the self-contained cases from Tests/shelf/src. Run from the project
# root after editing anything under src/, then commit the results.
#   accept/reference.pk  seeds + reference proofs
#   accept/goals.pk      seeds + goal statements
#   reject/NAME.pk       seeds + reference proofs + one wrong declaration
set -e
S=Tests/shelf/src
cat "$S/seed.pk" "$S/proofs.pk" > Tests/shelf/accept/reference.pk
cat "$S/seed.pk" "$S/goals.pk" > Tests/shelf/accept/goals.pk
rm -f Tests/shelf/reject/*.pk
for f in "$S"/reject/*.pk; do
  cat "$S/seed.pk" "$S/proofs.pk" "$f" > "Tests/shelf/reject/$(basename "$f")"
done
