#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for f in QGTUpper QGTEdgeTransport QGTActiveTransport QGTEdgeCapacity QGTRectCapacity; do
  lean -o "$f.olean" "$f.lean"
done
lean QGTActiveExamples.lean
lean QGTRectCapacityExamples.lean
