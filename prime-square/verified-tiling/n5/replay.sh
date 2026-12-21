#!/bin/sh
set -eu
: "${LEAN:=lean}"
export LEAN_PATH=.
"$LEAN" --version
for mod in RowParity LongWidth AxisForce MixedBridge GridCrossing WidthSpread CrossingBridge FiniteNormalize FiniteShapes ConnectedCuts FiniteCover FinitePlacements Reflect Small5 ShapesEq5 Actual5; do
 "$LEAN" -o "$mod.olean" "$mod.lean"
done
