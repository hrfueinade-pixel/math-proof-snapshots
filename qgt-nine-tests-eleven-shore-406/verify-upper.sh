#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$(pwd)
prior="$src/../qgt-nine-tests-ten-shore-419"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cp "$src"/upper/* "$tmp/"
cat "$prior"/data/claims.gz.part-* | gzip -dc >"$tmp/claims419.qcache"
cat "$prior"/data/triple.gz.part-* | gzip -dc >"$tmp/triplecaps-verified-dec25.tsv"
cp "$prior"/accelerated/paircaps-dec25.tsv "$prior"/accelerated/fourcut_data.h "$tmp/"
cd "$tmp"
bash replay.sh
