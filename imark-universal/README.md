# Uniform convergence for one-step subtraction and arbitrary finite divisor sets

**Theorem.** Let D be a finite nonempty set of integers at least 2. In normal-play i-Mark with exactly one subtraction move, subtract 1, and exact division by any member of D, there is a constant C(D) such that a guess from any seed agrees with the true Sprague–Grundy sequence by at most C(D) later positions. A guess uses its preceding value for the subtraction follower and the true values of all division followers, as defined by [Nivasch–Rubinstein](https://arxiv.org/html/2503.23196v1#S2). Agreement persists. In particular, for fixed D their algorithm computes the exact value at n in O(C(D)(log n)^|D|) arithmetic operations and space.

**Proof.** If D contains d for which (2 in D implies d is even) and (3 in D implies d is not 2 modulo 3), the CRT construction in [the residue-pair proof](RESIDUE-PAIR.md) produces a successful residue modulo lcm(D). It gives C(D) = d·lcm(D)+d+1. Such d exists if 2 is absent (choose 3 when present), if 3 is absent (choose 2 when present), or if both are in D and D has an even member congruent to 0 or 4 modulo 6. If neither is present any d works.

Otherwise D contains 2 and 3 and every even member is 2 modulo 3. The [15-inference certificate and CRT lift](FORCING-CERTIFICATE.md) gives C(D)=7560P+57, with P as specified there. The proof uses the exact legal-move relation, not empirical gap bounds; `python -B -S verify.py` replays the fixed certificate. This completes the case split. Empty divisor sets do not have this reset property (the two parity phases can stay distinct); arbitrary subtraction sets are not covered.

**Lean.** `Universal.lean` proves the full bounded-gap theorem for the exact mex recurrence. `ConcreteGame.lean` defines the true Grundy sequence by well-founded recursion, defines the guess from every seed and initial value, and instantiates the theorem as `IMarkNine.uniform_iMark`. The source bootstrap of Lean 4.19 checked both statements with only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorry` or `native_decide`. The final pinned Lean 4.19.0 replay passes with the same axiom audit. Verify with `sh verify.sh`.

The Lean easy case uses a slightly simpler and coarser period than the paper proof: modulus 36 simultaneously handles factors 4, 9, and 6 and the applicable conditions at 2 and 3. All remaining divisors have a prime factor of size at least 5; each of the three affine forms rules out at most one residue there. The hard case checks all sixteen small congruences, constructs safe residues for the large primes, and combines them by CRT. The polynomial-time consequence uses the published algorithm and is not itself formalized here.

**Scope.** The theorem is scoped to the subtraction set {1}, and the bound is not claimed sharp. Compare exact claims, original and revised publication records before any assertion of novelty. The 383-step theorem for D={2,3,5} remains a sharper example, not a separate unrestricted result.


Research snapshot; AI-assisted work. No claim of priority or peer review.
