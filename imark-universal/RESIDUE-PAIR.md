# The residue-pair method for i-Mark

Primary baseline: Nivasch–Rubinstein, [A convergence technique for the game i-MARK](https://arxiv.org/html/2503.23196v1), §§2–5. Uniform convergence gives their exact polynomial-time algorithm for fixed move sets. Their general extension question is broader than our proposed class. No priority claim.

## Hand lemma: residue-pair reset
Fix a finite D of integers >=2. Suppose there exist d in D and a residue a modulo M=lcm(D) such that none of a+1, da+1, d(a+1)+1 is divisible by any member of D. Then along k=a mod M, at least one of k,k+1 is a P-position (zero Grundy value), since k+1 has a single move, subtract 1. Call such a position b. At db the division by d makes a move to b, so *every* guess with correct division followers assigns a positive value to db irrespective of the guessed preceding value. At db+1 the only move is subtraction, so every guess assigns it zero. For any seed s, choose k>s/d in the progression, at most s/d+M; the ensuing reset is within dM+d+1 steps. From the reset onward the values agree by determinism. No external computations are required for this implication.

For a=0, the three modular tests hold whenever no e in D divides d+1. In particular this proves the bound for arbitrary D containing 2 but not 3, and whenever min(D)+1 is absent. With d=4 and D containing 4 but not 5 it applies as well even if both 2 and 3 occur.

## Exact classification of the residue-pair test

For fixed d in D, a residue a satisfying the three nondivisibility conditions exists **if and only if**
(1) 2 in D implies d is even and (2) 3 in D implies d is not 2 modulo 3.
Thus the test works for every finite D with at least one such d. A D with both 2 and 3 works by this test exactly when it contains an even element congruent to 0 or 4 modulo 6. This is an exact classification of the test, **not** of convergence; e.g. the published two-divisor convergence theorem handles {2,3} differently.

Necessity: if 2 is present, a must be even by F1=a+1, and odd d would make F3=d(a+1)+1 even. If 3 is present and d=2 mod 3, the three roots mod 3 of F1, F2=da+1, F3 are respectively 2,1,0.

Sufficiency: insist that a is even. F1 and F2 are odd; F3 is also odd if d is even. If d is odd, choose a modulo 3 such that F3 is not zero modulo 3 (at most one forbidden root). If 3 belongs to D, use a=0 modulo 3 instead, which makes F1,F2 equal to 1 mod 3 and F3=d+1 nonzero mod 3. This also handles the possible element 6: when d is even F3 is odd, and when d is odd the choice modulo 3 protects F3. It handles elements 2 and 3 when present, by the stated hypotheses.

For each other e in D, assign any prime power dividing it that is >=4; such a power exists since only 1,2,3,6 lack one. For each prime p used, let p^j be the smallest assigned power. For p>=5 each form has at most one root modulo p^j (when p divides d, F2 and F3 have no root); three forbidden residues cannot exhaust the modulus. For p=2, restrict to the even lifts; only F3 could vanish and it has at most one root, while there are >=2 lifts. For p=3, restrict to the chosen residue modulo 3; there are >=3 lifts, and at most two roots of the three forms can lie in that residue (F2 and F3, if invertible, have distinct roots mod 3). Thus a simultaneous safe residue exists for each selected prime power. CRT combines these constraints, using the already chosen residues modulo 2 and 3 if no higher power is selected there. Avoiding the smallest assigned power implies avoiding each larger power of the same prime, hence all assigned divisors. The outcome can be reduced modulo lcm(D) without changing the original nondivisibility tests.

The forcing step itself is the general form of Observation 5 in Nivasch–Rubinstein, §3. The claim here is the exact arithmetic classification of when that two-position forcing pattern exists, and the resulting arbitrary-cardinality family. No prior matching classification was found in a targeted check; do not claim priority without more checking.

The Lean proof uses an alternative CRT construction with modulus 36 and distinct prime moduli at least 5. See `Reset.lean`, `EasyLocal.lean`, and `EasyProgression.lean`. The formal convergence theorem uses sufficiency of the criterion, not its converse.
