# A Lean 4 lower bound for nine adaptive quantitative tests

The kernel-checked result is that one can recover the two hidden labels
for every hidden pair on shores of sizes 9 and 432, using at most 9 tests.
It proves the lower bound only. The 433 exclusion is separate computational work.

## Reproduce

Use Lean 4.19.0 (release), Python 3 and a POSIX shell. No mathlib or C++ solver
is needed. From the unpacked directory run

    sh verify.sh

This regenerates the proof data from strategy432.json and compares it byte
for byte with Winning.lean. It builds the Lean modules in a fresh directory,
tests small positive and negative examples, and audits the imported results.
For a Lean-only replay from the bundled generated source, use

    export LEAN_PATH="."
    lean -o Checker.olean Checker.lean
    lean Examples.lean
    lean -s 65536 -o Winning.olean Winning.lean
    lean Audit.lean

The four audited theorems are QGT.check_sound, QGT.verified432,
QGT.identifies432 and QGT.lower432. Each reports no axioms. Winning.lean
uses decide +kernel. No native_decide, user axioms, or external solver verdicts
enter these proofs. The ordinary Lean kernel and its reduction of closed
natural number expressions remain part of the trusted implementation.

## What is checked

An ask node stores a natural number as a bit mask for its pool and three
children for counts 0, 1 and 2. The input labels for row i and local column j
are i and rows+j. A mask is interpreted on those finite shores only.
A stop node names a local pair. The execution function consumes one unit of
fuel per ask and returns none on an attempted test after the budget is spent.
At a stop it returns the guess without consuming fuel. Branch selection uses
only the sum of the two membership bits. Thus correct decoding also precludes
two different hidden pairs ending at the same leaf.

The final statement, unfolded, is

    ∃ tree : QGT.Tree, ∀ i j : Nat, i < 9 → j < 432 →
      QGT.run 9 i j 9 tree = some (i,j)

Checker.lean proves the generic implication from a Boolean check to this
universal property for arbitrary dimensions and budget. Winning.lean supplies
the specific tree, checks all 3,888 pairs, and applies the implication.
Audit.lean also checks the unfolded statement by direct type checking.

The original JSON lists pools by answer history. It uses global labels
0 through 8 and 9 through 440. generate.py embeds those pools and fills
leaf guesses by routing pairs, using (0,0) for unreachable leaves.
Correctness of the resulting strategy does not assume that the translator
was right. Lean checks the resulting tree directly. The byte correspondence
with the JSON is checked by the reproduction script outside Lean.
The input JSON SHA-256 is
0beaaa479b0166070e601d6afb72730ea99b59d9a5ecff59eb4ff7ba957ac997.

For another instance, use the same Tree, check and check_sound definitions.
Only the generator and final concrete declarations need to change.
