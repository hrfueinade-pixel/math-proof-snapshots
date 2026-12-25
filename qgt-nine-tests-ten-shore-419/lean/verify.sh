#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT HUP INT TERM
python3 generate.py > "$tmp/Winning.lean"
cmp Winning.lean "$tmp/Winning.lean"
cp Checker.lean Audit.lean UpperFramework.lean RectangleFramework.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="."
lean -o Checker.olean Checker.lean
lean -s 65536 -o Winning.olean Winning.lean
lean Audit.lean
lean -o UpperFramework.olean UpperFramework.lean
lean RectangleFramework.lean
