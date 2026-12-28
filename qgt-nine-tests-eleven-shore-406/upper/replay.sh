#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c inputs.sha256
g++ -std=c++17 -O3 -march=native reusecert.cpp -o reusecert
g++ -std=c++17 -O3 -march=native tier.cpp -o tiers
./reusecert 407 > roots407.log
python3 frontier.py
jobs=()
for j in 0 1 2 3 4; do
 awk -v j="$j" -v L="$(wc -l < min-407.in)" 'int(((NR-1)*5)/L)==j' min-407.in | ./tiers 2 > "min407.$j.out" 2>"min407.$j.err" &
 jobs+=("$!")
done
for pid in "${jobs[@]}"; do wait "$pid"; done
python3 coverage.py | tee coverage.log
python3 check.py 407 | tee audit407.log
