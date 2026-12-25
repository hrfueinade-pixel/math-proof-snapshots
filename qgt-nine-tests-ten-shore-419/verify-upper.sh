#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$(pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cd "$tmp"
cat "$src"/data/claims.gz.part-* | gzip -dc >claims-final-complete.qcache
cat "$src"/data/minimal.gz.part-* | gzip -dc >minimal-complete.qcache
sha256sum -c "$src/data/SHA256SUMS"
python3 "$src/verify_monotone.py" claims-final-complete.qcache minimal-complete.qcache
g++ -O3 -std=c++17 "$src/replay_minimal_inductive.cpp" -o basic
g++ -O3 -std=c++17 "$src/replay_minimal_full_trie.cpp" -o full
# Prove the extra rejection tables used by the fast final layer. These
# are independently checked boundaries, not imported solver conclusions.
cp "$src"/accelerated/* .
cat "$src"/data/triple.gz.part-* | gzip -dc >triplecaps-verified-dec25.tsv
sha256sum -c "$src/data/triple.sha256"
python3 check_tables.py
python3 check_fourheader.py
python3 verify_fourcut.py
for a in audit_paircaps audit_triplecaps audit_triplecaps6; do
  g++ -O3 -std=c++17 "$a.cpp" -o "$a"
done
./audit_paircaps
./audit_triplecaps 5
./audit_triplecaps6 6
g++ -O3 -std=c++17 replay_r7.cpp -o accelerated
jobs="${JOBS:-8}"
mkdir replay
for r in 4 5 6; do
  prog=basic
  [ "$r" -lt 6 ] || prog=full
  pids=""
  i=0
  while [ "$i" -lt "$jobs" ]; do
    "./$prog" minimal-complete.qcache "$r" "$i" "$jobs" claims-final-complete.qcache "replay/r$r-$i.results" >"replay/r$r-$i.log" 2>&1 &
    pids="$pids $!"
    i=$((i+1))
  done
  for p in $pids; do wait "$p"; done
  python3 "$src/verify-level.py" "$r" "$jobs"
done
# Final seven-test pass uses verified lower-depth claims and audited
# tables. Any unknown is left out of the result file; the independent
# simple recursive verifier then attempts every remaining minimum.
pids=""
i=0
while [ "$i" -lt "$jobs" ]; do
  ./accelerated "$i" "$jobs" claims-final-complete.qcache "replay/r7-$i.results" >"replay/r7-$i-accelerated.log" 2>&1 &
  pids="$pids $!"
  i=$((i+1))
done
for p in $pids; do wait "$p"; done
pids=""
i=0
while [ "$i" -lt "$jobs" ]; do
  ./full minimal-complete.qcache 7 "$i" "$jobs" claims-final-complete.qcache "replay/r7-$i.results" >"replay/r7-$i.log" 2>&1 &
  pids="$pids $!"
  i=$((i+1))
done
for p in $pids; do wait "$p"; done
python3 "$src/verify-level.py" 7 "$jobs"
cp "$src/verify_root_coverage.py" .
python3 verify_root_coverage.py
