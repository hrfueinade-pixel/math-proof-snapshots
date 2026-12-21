#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean_cmd=${LEAN:-lean}
version=$("$lean_cmd" --version)
case "$version" in
  "Lean (version 4.19.0,"*) ;;
  *) printf 'Expected Lean 4.19.0; got %s\n' "$version" >&2; exit 1 ;;
esac
"$lean_cmd" AlternatingRake.lean
