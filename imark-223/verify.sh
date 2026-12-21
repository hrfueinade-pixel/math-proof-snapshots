#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=${LEAN:-lean}
ver=$("$lean" --version)
case "$ver" in
  *"version 4.19.0,"*) ;;
  *) echo "Expected Lean 4.19.0, got $ver" >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
export LEAN_PATH="$out"
for u in CRTCore Reset NineCertificate GameBridge DivisorGuards ArithmeticGuards LargePrime HardProgression EasyLocal EasyProgression Universal ConcreteGame Stride Residues EasyStride HardStride Converges ConcreteStride Parity; do
  f="$u.lean"
  [ -f "$f" ] || f="../imark-universal/$u.lean"
  [ -f "$f" ] || f="../imark-coprime-stride/$u.lean"
  cp "$f" "$out/$u.lean"
  "$lean" --root="$out" -o "$out/$u.olean" "$out/$u.lean"
done
cat > "$out/Audit.lean" <<'LEAN'
import Parity
#print axioms IMark223.converge223
LEAN
"$lean" --root="$out" "$out/Audit.lean" >"$out/axioms" || { cat "$out/axioms"; exit 1; }
cat "$out/axioms"
python3 -B -S - "$out/axioms" <<'PY'
import re, sys
s = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r"'IMark223.converge223' depends on axioms: \[([^]]*)\]", s)
assert m and set(m[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, s
PY
