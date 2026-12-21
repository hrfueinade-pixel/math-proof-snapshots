#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B -S generate.py > "$tmp/Winning.lean"
cmp "$tmp/Winning.lean" Winning.lean
cp lean-toolchain Checker.lean Examples.lean Audit.lean "$tmp/"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
cd "$tmp"
lean -o Checker.olean Checker.lean
lean Examples.lean
lean -s 65536 -o Winning.olean Winning.lean
lean Audit.lean > audit.log
cat audit.log
for t in check_sound verified432 identifies432 lower432; do
  grep -Fxq "'QGT.$t' does not depend on any axioms" audit.log
done
