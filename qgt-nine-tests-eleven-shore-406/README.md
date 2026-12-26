# Nine adaptive quantitative tests: eleven-item shore, exact endpoint 406

**Result (computer-assisted, not fully formalized in Lean).** Let $n(k,m)$ be the largest $N$ such that two disjoint sets of sizes $m,N$, each containing exactly one hidden item, admit an adaptive strategy identifying both hidden items in at most $k$ quantitative tests. A test selects any subset of the union and returns the number of hidden items selected (0, 1, or 2). Then

$$
n(9,11)=406.
$$

This is the fixed-shore endpoint, not the unrestricted two-defective eleven-test problem. The result extends the repository's [ten-item-shore endpoint](../qgt-nine-tests-ten-shore-419/README.md). It uses the rectangle frontiers through eight tests in Fedor Karpelevitch, [Certified exact bounds for adaptive quantitative group testing with two defectives (arXiv:2609.38489v1)](https://arxiv.org/abs/2609.38489v1), especially Table C.1. The subsequent [fixed-shore paper (arXiv:2611.09076v2)](https://arxiv.org/abs/2611.09076v2) gives all-budget formulas for shores six to eight. No priority or peer-review claim is made.

## Lower bound: explicit labelled strategies

The two independent strategies select actual labels 0–10 and 11–416. Start at the empty answer history and use the selected set in the corresponding JSON entry. Append the observed answer. When there is no further test, the decoder maps that history to the unique hidden pair.

- [Strategy 1](lower/strategy11x406.json), [decoder](lower/decode.json): 4,466 pairs; 3,605 reachable test nodes; 1, 72, and 4,393 pairs finish at depths 7, 8, and 9 respectively.
- [Strategy 2](lower/alternative/strategy11x406.json), [decoder](lower/alternative/decode.json): 4,466 pairs; 3,600 reachable test nodes; 2, 72, and 4,392 pairs finish at depths 7, 8, and 9 respectively.

The first tests select four rows and 194 or 192 columns, respectively. The compact move lists and [label expansion](lower/label11.py) are included. The independent forward-simulation checker and a separate recursive labelled-pair partition checker enumerate every possible hidden pair and verify uniqueness, reachability and test depth.

```sh
sh verify-lower.sh
```

## Upper bound: 407 is impossible

The following is the reduction linking the finite computation to the stated theorem.

Represent a candidate set by a vertex-disjoint union of complete bipartite rectangles; a hidden pair is an edge of one rectangle. The initial state is a single $11\times407$ rectangle. In a rectangle $(h,w)$, a test selects $a$ vertices on the first side and $b$ vertices on the second side. Its three answer branches retain exactly the rectangles

| Answer | Remaining rectangles |
| --- | --- |
| 0 | $(h-a,w-b)$ |
| 1 | $(h-a,b),(a,w-b)$ |
| 2 | $(a,b)$ |

Empty rectangles disappear. The chosen counts may be different in each component, and independent transposition or relabelling of components preserves solvability. A state is solvable in $r>0$ tests iff there is a test for which all three answer states are solvable in $r-1$ tests. With zero tests, at most one candidate pair is solvable. This is the exact labelled decision-tree recurrence; the preceding snapshot includes its [Lean formulation](../qgt-nine-tests-ten-shore-419/lean/RectangleFramework.lean). Restricting to subrectangles or deleting components also preserves solvability. Thus an impossible substate certifies impossibility of every state containing it.

### Necessary rejection rules and dependencies

Let $U_r(h)$ be the published maximum width of a searchable rectangle of height $h$ with $r$ tests (Table C.1 of arXiv:2609.38489v1). A component with width exceeding $U_r(h)$ is impossible. Pad strategies to $r$ tests. For fixed positions of the $j$ non-middle answers, each row determines at most one possible transcript: its membership in the current test fixes a 0 or 2 answer at each such position, given the earlier answers. Across $g$ rows there are at most $\min(g,2^j)$ such transcripts. Consequently the sum of the largest $g$ row widths cannot exceed $\sum_{j=0}^r \binom rj\min(g,2^j)$.

There is also an inverse pair bound. If a two-rectangle state $(a,b),(c,d)$ is searchable with $r$ tests, reduce its widths to $b^\prime=\min(b,U_r(c))$ and $d^\prime=\min(d,U_r(a))$. It can then serve as the mixed child of an $(a+c)\times(b^\prime+d^\prime)$ rectangle: the pure children have sizes $a\times d^\prime$ and $c\times b^\prime$, each searchable within $r$. Hence $b^\prime+d^\prime\le U_{r+1}(a+c)$. The verifier applies these necessary constraints, audited pair/triple/four-component bounds, and previously established negative states from the [419 proof](../qgt-nine-tests-ten-shore-419/MANUSCRIPT.md). All inherited input files are checked by SHA-256. The only four-component checker change is extending its arrays from 11 to 12 entries to accommodate eleven rows.

### Exhaustive coverage and final recursion

Complementing the first test exchanges answers 0 and 2, so its selected row count need not exceed five. Independently bounding the four resulting pure and mixed rectangles leaves 72 possible openings. For every opening, enumerate every second test in the mixed state (the two pure first-answer states need not be solved if its mixed state is impossible). Complementing the second test permits taking at most half of the rows of its first component. The exact root enumeration and independent Python coverage produce:

| Second-test disposition | Count |
| --- | ---: |
| Basic necessary-bound rejection | 772,517 |
| Contains a previously verified negative substate | 6,278 |
| Remaining mixed children | 25,907 |

The remaining children reduce by componentwise deletion within the same height profile to 15,141 representatives. The verifier recomputes necessary bounds by increasingly expensive recursive stages, using the same complete cut for each of its three child checks. At cutoff two it optimistically accepts unresolved shorter states; hence every genuinely solvable state survives, by induction on the test budget. A completed negative verdict is conclusive, irrespective of this optimistic stopping rule. All 15,141 representatives are rejected, without counting an unfinished search or missing result as a negative. The coverage checker reconstructs the restriction for every remaining child and checks all result IDs exactly once; the root checker independently re-enumerates the cuts and checks the inherited embeddings and correspondence to the batch inputs. Hence no first test works at 407. Restricting any larger instance to 407 columns proves the upper bound for all larger instances.

```sh
sh verify-upper.sh
```

The upper wrapper operates in a temporary directory, reconstructs the required tables and negative-state cache from the preceding snapshot in the same checkout, checks the hashes, compiles the C++17 code, recomputes all root and worker obligations, then runs the two Python audits. To independently replay the inherited certificate and its supporting acceleration tables, run `sh ../qgt-nine-tests-ten-shore-419/verify-upper.sh` separately. The rectangle bounds through eight tests are a published mathematical input, not a new claim here. No probabilistic tests enter the exclusion.

## Verification and limitations

On December 26, 2026 (UTC), a fresh upper run from source returned exit status 0, with five workers, GCC 14.2.0 and Python 3.12.16 on a little-endian host. See [fresh replay log](receipts/replay.log) and [worker receipts](receipts/fresh-replay.tar.gz). All 15,141 representative results, 25,907 mixed children, and 72 openings passed final coverage. The lower checks independently passed for both strategies. The scope is an exact finite computer-assisted endpoint; neither the full upper certificate nor the new lower strategies have been formalized in Lean here. The proof and computational checkers were prepared with AI assistance and are offered for independent review. No general fixed-shore formula is asserted.
