# Symmetric and monotone path tiles in prime squares

Research snapshot: two proved families of special cases of [MathOverflow 487157](https://mathoverflow.net/questions/487157), not a solution of the unrestricted problem.

The written proofs in [paper.md](paper.md) and `paper.tex` show that if a connected (p)-cell lattice tile admits a nonidentity square symmetry (up to translation), or is a monotone lattice path, then every tiling of the prime-order square by its congruent copies consists of bars. Reflections and rotations may both be used. The arguments invoke V. Jandhyala's [fixed-reflection/half-turn theorem](https://vamshij.com/research/prime-squares-half-turns/).

## Additional complete Lean theorems

The [verified tiling collection](verified-tiling/README.md) contains three additional scoped results: the four-singleton parity obstruction, the general long-width obstruction for odd squares, and the finite width n−2 cases n = 5, 7, 9. Each is formalized end to end for its stated hypotheses, with all eight square symmetries and actual exact board partitions. None settles the unrestricted prime-square question.

The [global topology and phase dual collection](global-topology/README.md) separately proves single simple tile perimeters, deletion-connectivity and residue-sensitive boundary constraints in Lean 4.33.1. These are additional necessary conditions, not the full conjecture.

## Verification scope of the earlier written results

The included Lean code verifies the algebraic and geometric components, not the entire written theorem:

- `PrimeSquareCore.lean`: odd-count arithmetic, orientation classification, and algebraic rearrangement under stated hypotheses.
- `PrimeSquareGeometry.lean`: connectivity, uniform-column bars, and uniform-diagonal monotone paths.
- `PrimeSquareBridge.lean`: integer polynomial UFD and cyclotomic theory, coordinate and diagonal projection dichotomies, and projected placement identities.
- `PrimeSquareGeometryCoverFull.lean`: extended standalone copy of the bridge, with signed coordinate normalization, actual finite placed-cell cover reindexing and ordinary-coordinate geometric alignment. It assumes a placed-cell equivalence and stated central-symmetry coordinate data; it does not formalize every square isometry or the full classification.

The recorded builds used Lean 4.19.0, Mathlib v4.19.0 (commit c44e0c8ee63ca166450922a373c7409c5d26b00b), and only standard axioms. No `sorry`, `admit`, custom mathematical axioms or `native_decide` were used in these sources. Full symmetry classification, the cited reflection theorem, and the monotone-path tiling argument remain written rather than end-to-end Lean checked.

## Reproduce

Install elan and run the following from this directory. A fresh checkout needs network access to fetch Mathlib and its cache.

```sh
lake update
lake exe cache get Mathlib/RingTheory/Polynomial/UniqueFactorization.lean Mathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean Mathlib/RingTheory/Polynomial/Cyclotomic/Eval.lean Mathlib/RingTheory/Int/Basic.lean Mathlib/Tactic/Ring.lean Mathlib/Data/List/OfFn.lean
lake env lean PrimeSquareCore.lean
lake env lean PrimeSquareGeometry.lean
lake env lean PrimeSquareBridge.lean
lake env lean PrimeSquareGeometryCoverFull.lean
```

The checked build records are included separately. The full mathematical question remains open; no priority or peer-review claim is made. AI tools assisted proof development, verification, and manuscript preparation.
