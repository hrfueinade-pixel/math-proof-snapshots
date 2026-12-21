#!/bin/sh
set -eu
: "${LEAN:=lean}"
export LEAN_PATH=.
"$LEAN" --version
for mod in RowParity LongWidth AxisForce MixedBridge GridCrossing WidthSpread CrossingBridge FiniteNormalize FiniteShapes ConnectedCuts Reach AdjShapes FiniteCover FinitePlacements Reflect BoxPlacements; do
 "$LEAN" -o "$mod.olean" "$mod.lean"
done
for i in $(seq 0 8); do "$LEAN" -o "Orbit7Chunk$i.olean" "Orbit7Chunk$i.lean"; done
"$LEAN" -o Orbit7Join.olean Orbit7Join.lean
"$LEAN" Actual7.lean

"$LEAN" AuditAll.lean
