#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$PWD
: "${LEAN:=lean}"
# Resolve executable before entering temporary working directories.
LEAN=$(command -v "$LEAN")
case "$LEAN" in /*) ;; *) LEAN="$PWD/$LEAN";; esac
export LEAN
version=$("$LEAN" --version)
case "$version" in
  "Lean (version 4.19.0,"*) ;;
  *) printf 'Expected Lean 4.19.0, got %s\n' "$version" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
replay() {
  d=$1
  mkdir "$tmp/$d"
  for source in "$root/$d/"*.lean; do [ ! -f "$source" ] || cp "$source" "$tmp/$d/"; done
  cp "$root/$d/"*.sh "$tmp/$d/"
  if [ -f "$root/$d/common-modules.txt" ]; then
    while read -r module; do
      cp "$root/common/$module" "$tmp/$d/"
    done < "$root/$d/common-modules.txt"
  fi
  if [ "$d" = n9 ]; then
    cp "$root/$d/modules9.txt" "$root/$d/sources.sha256" "$tmp/$d/"
  fi
  printf '\n== %s ==\n' "$d"
  (cd "$tmp/$d" && sh replay.sh)
}
case "${1:-all}" in
  singleton|long-width|n5|n7|n9|endpoint) replay "$1" ;;
  all) for d in singleton long-width n5 n7 n9 endpoint; do replay "$d"; done ;;
  *) printf 'Usage: sh verify.sh [all|singleton|long-width|n5|n7|n9|endpoint]\n' >&2; exit 2 ;;
esac
