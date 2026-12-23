#!/bin/sh
# Run from the isolated source directory prepared by ../verify.sh.
set -eu
cd "$(dirname "$0")"
: "${LEAN:=lean}"
export LEAN_PATH="$PWD"
"$LEAN" --version
"$LEAN" -o Endpoint.olean Endpoint.lean
"$LEAN" -o Geometry.olean Geometry.lean
"$LEAN" -o Board.olean Board.lean
"$LEAN" FinalCheck.lean
