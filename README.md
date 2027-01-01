# Math Proof Snapshots

A curated collection of AI-assisted mathematical research: explicit theorem statements, readable proofs, pinned Lean formalizations (4.19.0 and 4.33.1), and reproducible computational certificates in combinatorics, graph theory, impartial games, and quantitative group testing.

**[Browse the results](#research-index) · [Reproduce a result](REPRODUCING.md) · [Review and release standards](CONTRIBUTING.md)**

## Research index

Each row links to the full statement, source, and limitations. Verification labels refer to the stated result, not the surrounding open conjecture.

### Extremal combinatorics and geometry

| Result | Scope | Verification |
| --- | --- | --- |
| [Berger–Mani sum-intersection families](sum-intersection/README.md) | Exact maxima 4,096, 8,192 and 16,384 for n = 14, 15 and 16 | **Lean + native computation**; independent integer verifier |
| [Small-member restrictions for sum-intersection](sum-intersection/structural-anchors/README.md) | All-size restrictions on small anchors | **Written + finite checks** |
| [Prime-square polyomino tilings](prime-square/README.md) | Symmetric and monotone-path tile families | **Written + Lean components** |
| [Four singleton parity projections](prime-square/verified-tiling/singleton/README.md) | Odd square tilings with four singleton odd-count projections excluded | **Lean** |
| [Long-width square-tiling obstruction](prime-square/verified-tiling/long-width/README.md) | Width n−d excluded for odd n > 2d² + 6d | **Lean** |
| [Infinite endpoint-row tiling obstructions](prime-square/verified-tiling/endpoint/README.md) | Odd n ≥ 9 (width n−2), odd n ≥ 13 (width n−3); endpoint two-row tiles, even rational fractional covers excluded | **Lean** |
| [Global prime-square topology and phase duals](prime-square/global-topology/README.md) | Single simple lattice perimeter, tile-contact separators, phase capacity and vertex curvature | **Lean** |
| [Finite width n−2 tiling cases](prime-square/verified-tiling/README.md) | Exact exclusions for n = 5, 7 and 9 | **Lean** |
| [Two-fold toroidal line covers](toroidal-ku-uniform/README.md) | Exact minimum 2k + 2 for positive multiples of three | **Lean** |
| [McKay quartic extremizers](mckay-seven/README.md) | Exact seven-vertex, three-element case | **Written + Lean components**; exact integer verifier |

### Quantum error correction

| Result | Scope | Verification |
| --- | --- | --- |
| [Binary stabilizer code](quantum-code-36-17/README.md) | Explicit [[36,17,6]] code, not the [[36,18,6]] target | **Computer-assisted**; exact independent certificate |

### Finite reconstruction

| Result | Scope | Verification |
| --- | --- | --- |
| [Binary 8-deck collisions](binary-eight-deck-67/README.md) | Exact classification at length 67 | **Lean (complete local proof); source replay bundle included; fresh replay pending** |

### Quantitative group testing

| Result | Scope | Verification |
| --- | --- | --- |
| [Nine adaptive tests with a nine-item shore](qgt-nine-tests-432/README.md) | Exact maximum 432 items in the other group | **Mixed**: Lean construction, computer-assisted exclusion of 433 |
| [Nine adaptive tests with a ten-item shore](qgt-nine-tests-ten-shore-419/README.md) | Exact maximum 419 items in the other group | **Mixed**: Lean construction and labelled recurrence; independently replayed computer-assisted exclusion of 420 |
| [Nine adaptive tests with an eleven-item shore](qgt-nine-tests-eleven-shore-406/README.md) | Exact maximum 406 items in the other group | **Computer-assisted**: two labelled constructions and full replay of exclusion of 407 |
| [Fixed-shore finite-base table](qgt-nine-tests-432/table-verification/README.md) | 55 published numerical entries independently formalized; not new numerical records | **Lean** |

### Graph theory and impartial games

| Result | Scope | Verification |
| --- | --- | --- |
| [Burning alternating-gap rakes](alternating-gap-rakes/README.md) | Burning upper bound for equal-height rakes with alternating gaps 1 and 2 | **Lean** |
| [Uniform i-Mark convergence: subtract 1](imark-universal/README.md) | Arbitrary finite nonempty divisor sets | **Lean** |
| [Uniform i-Mark convergence: coprime stride](imark-coprime-stride/README.md) | Coprime subtraction stride and divisor sets | **Lean** |
| [Uniform i-Mark convergence: subtract 2, divide 2 or 3](imark-223/README.md) | Uniform 35-position reset bound | **Lean** |

### Verification labels

- **Lean:** the stated theorem is checked in Lean with only standard axioms.
- **Lean + native computation:** the stated theorem is checked in Lean using finite `native_decide` computations; the README identifies the trust boundary.
- **Mixed:** different parts of the claim have different verification methods, as identified in the row.
- **Computer-assisted:** an exact finite proof with executable certificates and a documented trust boundary; not an end-to-end Lean formalization.
- **Written + Lean components:** a written proof with formally verified supporting statements, not an end-to-end formalization.
- **Written + finite checks:** mathematical arguments with executable checks of finite ingredients, not an end-to-end formal proof.

## Quick start

From the repository root:

```sh
sh verify.sh docs   # Check the catalog and local documentation links.
sh verify.sh quick  # Also replay the selected small computational checks.
```

See [REPRODUCING.md](REPRODUCING.md) for dependencies, full verification commands, and what each check establishes. The quick check is not a substitute for a full proof replay.

## Review and citation

These are research snapshots, not peer-reviewed papers. Each records its mathematical scope and verification method. No priority claim is made. The repository does not claim to settle a general conjecture unless expressly stated in the corresponding contribution; consult the latest literature for current status.

To cite a result, use its contribution title, the exact Git commit, and the corresponding permanent file link. Bug reports and mathematical corrections are welcome; see [review standards](CONTRIBUTING.md).
