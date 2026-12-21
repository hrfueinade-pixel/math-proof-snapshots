#!/bin/sh
set -eu
: "${LEAN:=lean}"
export LEAN_PATH=.
"$LEAN" --version
for module in RowParity LongWidth AxisForce MixedBridge GridCrossing WidthSpread; do
 "$LEAN" -o "$module.olean" "$module.lean"
done
"$LEAN" CrossingBridge.lean
