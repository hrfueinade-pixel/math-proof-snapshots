#!/bin/sh
set -eu
: "${LEAN:=lean}"
export LEAN_PATH=.
sh verify-prime-odd-d4.sh
for module in PrimeParityBoardFull PrimeParitySingleton PrimeParityNonalignedExample; do
  "$LEAN" -o "$module.olean" "$module.lean"
done
