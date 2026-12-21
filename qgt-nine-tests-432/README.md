# Nine quantitative tests: the exact nine-item frontier

There are two disjoint groups, with exactly one hidden item in each. A test selects a pool from both groups and returns 0, 1, or 2. With one group fixed at nine items, **the largest second group identifiable in nine adaptive tests is 432**.

| Claim | Verification |
| --- | --- |
| 432 is achievable | An explicit tree identifies all 3,888 hidden pairs. Lean 4.19.0 verifies the strategy and its nine-test bound without additional axioms. |
| 433 is impossible | An exhaustive computer-assisted proof rejects all 48 remaining first-test allocations. This half is **not** formalized in Lean. |

The work is AI-assisted. No peer-review or priority claim is made.

## Formal verification of the published base table

The separate [fixed-shore table verification](table-verification/README.md) package independently formalizes 55 of the 72 published finite-base exact maxima. The numerical entries are credited to the source literature. This does not formalize the nine-test exclusion of 433.

## Reproduce

Run from the math-proof-snapshots repository root:

```sh
(cd qgt-nine-tests-432 && python3 proof/replay.py)         # replay the strategy and inspect saved results
(cd qgt-nine-tests-432 && python3 proof/replay.py --full)  # recompute the exclusions; requires g++
(cd qgt-nine-tests-432/lean && sh verify.sh)               # recheck the positive theorem
```

The quick Python check does not recompute the 433 exclusions. The full run builds the C++17 search, checks the small rectangle bounds used by the search, and repeats the 48 opening verdicts. No private input or external data download is required by the replay.

- [Mathematical proof, recurrence and pruning rules](proof/README.md)
- [Lean theorem statement and trust boundary](lean/README.md)
- [Published rectangle bounds and problem context](https://arxiv.org/abs/2609.38489)
- [Exact formulas for smaller shores and the star bound](https://arxiv.org/abs/2611.09076)

## Additional independently checked Lean lemmas

The [upper-lean directory](upper-lean/CAPACITY.md) contains generic strategy transport, normalization and area-rejection lemmas, checked using Lean 4.19.0. From the repository root, run `(cd qgt-nine-tests-432/upper-lean && bash verify-capacity.sh)`. These lemmas support the mathematical justification of the search but do **not** certify the full upper exclusion.

The anonymous [manuscript source](paper.tex) and [independent replay evidence](audit/upper.log) provide more detail. The full rejection checker was independently recomputed in December 2026; all 48 openings were rejected, and undefined-behavior sanitization reported no diagnostic. `(cd qgt-nine-tests-432 && python3 audit/verify-openings.py)` checks coverage and hash of the saved log only.
