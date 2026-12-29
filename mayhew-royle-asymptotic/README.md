# Asymptotic realization of prescribed basis counts

**Written proof; internally audited, not Lean-formalized.** No claim is made that finite exceptions have been resolved, that this is peer reviewed, or that Left to Solve has accepted the result.

## Statement

There exists an absolute integer K such that whenever min(r,n−r) ≥ K, every integer 1 ≤ b ≤ C(n,r) occurs as the number of distinct indexed bases of a rank-r rational configuration of n labelled vectors. The proof gives no practical explicit cutoff. This is not a proof of the unrestricted Mayhew–Royle conjecture or of the uniqueness of the known exception (6,3,11).

The [manuscript](PROOF.md) uses controlled support constructions, common-core saturation interpolation, exact projection correction and rank induction. The [nested evaluation flag note](nested-flags/README.md) contains a separate partial construction and exact interval examples. Neither resolves the remaining finite cases. No numerical cutoff of m ≥ 1024r is claimed.

## Source

- [Fan–Wong, Building matrices with prescribed size and number of invertible submatrices](https://arxiv.org/abs/1402.6048).
- [Left to Solve problem statement](https://lefttosolve.com/p/mayhew-royle-conjecture-for-vector-configurations-every-m-r-p-0099).

## Verification

Run node verify.js (Node.js 18 or later) for 32 small saturation checks and 20 exact sum-gadget deficits. Run python3 nested-flags/verify.py (Python 3.10 or later) for the exact flag examples. These finite checks are not a verifier for the unbounded theorem. Read the manuscript for the full written argument. The work is AI-assisted and internally reviewed, not externally peer reviewed, and no priority claim is made.
