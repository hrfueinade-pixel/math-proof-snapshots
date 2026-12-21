#!/bin/sh
set -eu
: "${LEAN:=lean}"
export LEAN_PATH=.
sha256sum -c sources.sha256
while read -r m; do
  "$LEAN" -o "$m.olean" "$m.lean"
done < modules9.txt
"$LEAN" FinalCheck9.lean
