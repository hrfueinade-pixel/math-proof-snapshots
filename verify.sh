#!/bin/sh
# Auditable entry point. Run the scoped replays; never conflate them with proofs.
set -eu
cd "$(dirname "$0")"
mode=${1:-docs}
export PYTHONDONTWRITEBYTECODE=1
run() {
  printf '\n== %s ==\n' "$1"
  (cd "$1"; shift; "$@")
}
case "$mode" in
  docs|quick|lean) ;;
  *) echo "Usage: sh verify.sh [docs|quick|lean]" >&2; exit 2 ;;
esac
python3 scripts/check_catalog.py
case "$mode" in
  docs) ;;
  quick)
    run sum-intersection python3 verify.py
    run sum-intersection/structural-anchors node five-anchor-check.js
    run sum-intersection/structural-anchors node three-intersection-check.js
    run prime-square/verified-tiling/endpoint python3 verify.py
    run qgt-nine-tests-432 python3 proof/replay.py
    run qgt-nine-tests-432 python3 audit/verify-openings.py
    run qgt-nine-tests-eleven-shore-406 sh verify-lower.sh
    run qgt-nine-tests-432/table-verification python3 replay.py --verify-only
    run imark-universal python3 -B -S verify.py
    run imark-coprime-stride python3 -B -S verify.py
    run imark-223 python3 solve.py --check 1000000000000000000
    run toroidal-ku-uniform python3 verify.py
    run mckay-seven node verify.js
    run mayhew-royle-asymptotic node verify.js
    run mayhew-royle-asymptotic/nested-flags python3 verify.py
    ;;
  lean)
    version=$(lean --version)
    case "$version" in
      "Lean (version 4.19.0,"*) ;;
      *) printf 'Expected Lean 4.19.0, got %s\n' "$version" >&2; exit 2 ;;
    esac
    run sum-intersection lean SumIntersecting14.lean
    run sum-intersection lean SumIntersecting15.lean
    run sum-intersection lean SumIntersecting16.lean
    run prime-square/verified-tiling sh verify.sh endpoint
    run qgt-nine-tests-432/lean sh verify.sh
    run qgt-nine-tests-432/upper-lean bash verify-capacity.sh
    run alternating-gap-rakes sh verify.sh
    run imark-universal sh verify.sh
    run imark-coprime-stride sh verify.sh
    run imark-223 sh verify.sh
    run toroidal-ku-uniform sh verify.sh
    ;;
esac
printf '\nRequested %s checks passed. See REPRODUCING.md for limitations.\n' "$mode"
