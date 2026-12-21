#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean=${LEAN:-lean}
if ! command -v "$lean" >/dev/null; then
    echo "No local Lean executable. Set LEAN=/absolute/path/to/lean." >&2
    exit 127
fi
ver=$("$lean" --version)
case "$ver" in
    *"version 4.19.0-pre"*) if [ "${ALLOW_SOURCE_BOOTSTRAP:-0}" != 1 ]; then
        echo "Expected final Lean 4.19.0, got $ver." >&2; exit 2; fi ;;
    *"version 4.19.0"*) ;;
    *) echo "Expected Lean 4.19.0, got $ver." >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
export LEAN_PATH="$out${SOURCE_BOOTSTRAP_LIB:+:$SOURCE_BOOTSTRAP_LIB}"
audit() {
    if ! "$lean" --root="$out" "$1" >"$out/axioms.log" 2>&1; then
        cat "$out/axioms.log" >&2
        return 1
    fi
    cat "$out/axioms.log"
    python3 -B -S - "$out/axioms.log" <<'PY'
import re
import sys
with open(sys.argv[1], encoding='utf-8') as f:
    text = f.read()
assert 'sorry' not in text.lower(), text
blocks = re.findall(r"depends on axioms: \[([^]]*)\]", text)
assert blocks or "does not depend on any axioms" in text, text
for block in blocks:
    assert set(x.strip() for x in block.split(',') if x.strip()) <= {
        'propext', 'Classical.choice', 'Quot.sound'
    }, block
PY
}
for unit in CRTCore Reset NineCertificate GameBridge DivisorGuards ArithmeticGuards LargePrime HardProgression EasyLocal EasyProgression Universal ConcreteGame; do
    cp "$unit.lean" "$out/"
    "$lean" --root="$out" -o "$out/$unit.olean" "$out/$unit.lean"
done
cat >"$out/Audit.lean" <<'LEAN'
import ConcreteGame
#print axioms IMarkNine.universal_convergence
#print axioms IMarkNine.uniform_iMark
LEAN
audit "$out/Audit.lean"
