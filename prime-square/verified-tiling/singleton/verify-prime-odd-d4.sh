#!/bin/sh
set -eu
: "${LEAN:=lean}"
export LEAN_PATH=.
sh verify-prime-parity.sh
"$LEAN" -o PrimeParityEnergy.olean PrimeParityEnergy.lean
"$LEAN" -o PrimeParityOddD4.olean PrimeParityOddD4.lean
