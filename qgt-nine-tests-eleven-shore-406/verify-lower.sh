#!/bin/sh
set -eu
cd "$(dirname "$0")/lower"
python3 verify.py strategy11x406.json
python3 verify.py alternative/strategy11x406.json
python3 verify_partition.py
