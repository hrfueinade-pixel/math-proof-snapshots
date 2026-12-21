#!/bin/sh
set -eu
L="${LEAN:-lean}"
"$L" --version
export LEAN_PATH="$PWD"
for m in PrimeParityCenter PrimeParityBoard PrimeParityBounds PrimeParityD4 PrimeParityFinal PrimeParityExample PrimeParityTiling; do "$L" -o "$m.olean" "$m.lean"; done
