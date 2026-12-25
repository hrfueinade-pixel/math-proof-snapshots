# An exact nine-test endpoint for adaptive quantitative group testing with a ten-item shore

**Research snapshot for mathematical review.** Prepared with AI assistance. No priority, peer-review, or formal verification claim beyond those explicitly stated below.

## Abstract

We give an explicit depth-nine strategy for the complete bipartite candidate graph $K_{10,419}$ and a finite, computer-assisted exclusion of $K_{10,420}$. Thus, in the notation of Karpelevitch [1], the maximum larger shore for a ten-item smaller shore and nine adaptive quantitative tests is $n(9,10)=419$. The construction is checked by Lean 4.19.0. The negative proof uses published complete frontiers through eight tests, elementary pruning lemmas, and exact finite enumeration of decision-tree cut choices. We describe its proof inputs and reproducibility checks. The unrestricted two-defective eleven-test maximum and the rest of the ninth bipartite frontier are not decided here.

## 1. Model and result

Let $G$ be a finite graph with one unknown edge. Testing a vertex subset reports the number of endpoints of that edge in the subset, with the next test depending on past answers. Write $M(G)$ for the smallest worst-case depth of a strategy identifying the edge. In the complete bipartite graph, exactly one defective is in each of two disjoint sets. Define
$$n(r,m)=\max\{w\ge m:M(K_{m,w})\le r\}.$$

**Theorem.** $n(9,10)=419$.

The proof consists of a checked construction and an exhaustive exclusion at the adjacent value; any searchable $K_{10,w}$ with $w>420$ would restrict to a searchable $K_{10,420}$. The exact frontiers through eight tests from [1, Table C.1] are used as mathematical inputs. The published ninth frontier in [1, §3.3] is explicitly incomplete; [2] addresses fixed shores six through eight. Neither source supplies the ten-shore endpoint proved here. Further literature review is appropriate before asserting priority.

## 2. Exact state recurrence

After any transcript beginning at a complete bipartite graph, the remaining candidate graph is a disjoint union of complete bipartite graphs. Write its nonempty rectangles as a multiset of positive integer pairs $(h_i,w_i)$. A test selects $a_i$ row vertices and $b_i$ column vertices independently in component $i$. Its three children have rectangle lists
$$G_0 = \{(h_i-a_i,w_i-b_i)\}_i,$$
$$G_1 = \{(h_i-a_i,b_i),(a_i,w_i-b_i)\}_i,$$
$$G_2 = \{(a_i,b_i)\}_i,$$
with zero-size terms omitted. Every choice with $0\le a_i\le h_i$ and $0\le b_i\le w_i$ is realizable, and arbitrary selections with those cardinalities have isomorphic children. Component permutation and independent component transposition preserve solvability because the testing rule depends only on edge incidence, not on a global assignment of the two shore names.

For a state with at most one edge no test is needed. Otherwise the state is solvable with $r+1$ tests if and only if at least one legal count vector has all three children solvable with $r$ tests. The reverse implication combines the child strategies under the chosen test; the forward implication uses the first test of any valid strategy. Whole-test complementation exchanges $G_0$ and $G_2$ and leaves the mixed child isomorphic. This justifies considering $a_1\le h_1/2$ for the first component. For identical components, count pairs may be sorted lexicographically. Within a square component, the two counts may be ordered by its transposition. If the first component has exactly half its rows selected, complementation and (when applicable) reordering choose the smaller column count without losing a representative: after normalizing identical and square components, choose the complemented representative if no first half-row representative has column count at most half width.

The file `lean/UpperFramework.lean` proves the corresponding labelled decision-tree recurrence and restriction theorem in Lean. The companion file `lean/RectangleFramework.lean` now also proves that the three labelled outcome candidate relations equal the corresponding rectangle-union decompositions, and transports the exact solvability recurrence to those unions. The finite cardinality quotient and numerical pruning are not yet formalized.

## 3. Safe pruning and independent proof obligations

### 3.1 Restriction and row capacity

A searchable graph remains searchable after deletion of any vertices or edges: apply the old decision tree to the remaining hypotheses. If several rows share column vertices, replacing those columns by independent copies for each row only relaxes the problem, since every original test can be simulated by putting every copy into the pool exactly when its original is in the pool.

For a fixed hidden row and a specified set of $j$ positions of non-one answers among $r$ tests, the non-one answers are uniquely determined, with prior answers, by the known row's pool membership. There are at most $2^j$ patterns of 0/2 answers at those positions and at most $g$ distinct patterns if we consider $g$ rows. Padding shorter strategies to depth $r$ leaves identification possible. Thus every $g$-row subset contains at most
$$P_r(g)=\sum_{j=0}^{r}\binom rj\min(g,2^j)$$
candidate hypotheses. In practice it suffices to test the largest $g$ row degrees for each admissible $g$. If a partial state has row degrees $v_1\ge\cdots\ge v_\ell$, adding $j$ more rows must contribute at most
$$R_r(j)=\min_{0\le i\le\ell}\left(P_r(i+j)-\sum_{k=1}^i v_k\right).$$

For a proposed row split $a$ of a rectangle $(h,w)$, every outcome includes some of the new rows with degrees $b$ or $w-b$. For example, $k$ new unselected rows in outcome 0 imply $k(w-b)\le R_r(k)$; $k$ unselected and $l$ selected rows in outcome 1 imply $kb+l(w-b)\le R_r(k+l)$. These inequalities provide the integer lower and upper bounds used to omit impossible $b$ values. They are necessary, not claimed sufficient.

For a fixed partial row split into $g$ selected and $h$ unselected rows, selected rows feed outcomes 1 and 2; unselected rows feed outcomes 0 and 1. Consequently the total parent degree of any subsets of $i$ selected and $j$ unselected rows is at most $P_r(i)+P_r(j)+P_r(i+j)$. This gives an earlier row-split screen.

### 3.2 Published rectangle bounds and inverse cuts

Use $U_r(h)$ for the exact largest width of a searchable rectangle of height $h$, where both entries are in the published domain [1, Table C.1], extended by shore symmetry. For $r\ge 3$ in the stated ranges all values invoked by the inverse cuts are exact. The optimistic single-rectangle bounds used at budgets zero and one can only weaken rejection; they are not used as exact achievability inputs.

A state containing two rectangles $(a,b),(c,d)$ searchable in $r$ would imply that
$$\min(b,U_r(c))+\min(d,U_r(a))\le U_{r+1}(a+c).$$
Indeed, set $b'=\min(b,U_r(c))$ and $d'=\min(d,U_r(a))$. A test in $K_{a+c,b'+d'}$ has the restricted two-rectangle state as its mixed child, and the two pure rectangles $(a,d')$ and $(c,b')$ are searchable by the exact smaller-budget frontier. A contrary inequality contradicts the exact larger-budget frontier. This screen applies to any pair of components of a larger state by restriction.

A similar inverse argument excludes a four-rectangle state $(a,x),(b,y),(c,z),(d,w)$ when $m=a+b+c+d$ and $n=x+y+z+w>U_{r+2}(m)$, assuming that both
$$x+y\le U_{r+1}(c+d),\quad z+w\le U_{r+1}(a+b)$$
and the two states $(a,y),(c,w)$ and $(b,x),(d,z)$ are searchable at budget $r$. To see it, choose an initial test in $K_{m,n}$ with mixed child $(a+b,x+y),(c+d,z+w)$ and pure children $(a+b,z+w),(c+d,x+y)$. A second test in the mixed child has the four-rectangle state as its mixed child and the assumed searchable states as its pure children. If the four-rectangle state were searchable, the two tests and the five required continuations would contradict $U_{r+2}(m)$. The verifier reconstructs 1,791 such exclusions, using pair-of-rectangle positive subtrees obtained from separately replayed labelled strategies at sizes 414, 416, 417 and 418.

### 3.3 Finite recurrence and validated lookup bounds

The conservative verifier uses the exact test-count recurrence, the elementary rectangle and row-capacity bounds, inverse pair bounds, and restriction. It may treat a state optimistically as searchable to avoid computations; this can prevent a refutation but cannot justify an otherwise invalid refutation. In particular, an unknown positive result is never counted as a proof of searchability in the theorem.

The acceleration tables are validated separately. For every listed pair or triple width cap, the checker confirms that the first width beyond that cap is impossible, unless the cap is already the trivial rectangle bound. Monotonicity excludes all greater widths. The verifier checks table coverage and uniqueness before applying them. The four-rectangle lookup is checked against the inverse two-cut certificates above. No additional unproved mathematical conjecture is used.

Partial-state screens hold because already-fixed parts of the three children are subgraphs of every completion. Minimal-width completions similarly form contained subgraphs, so ruling one out rules out every possible completion. The verified lower-depth cache and dominance tables contain only proved negative states. Stored cache entries are canonical multisets, not additional axioms.

### 3.4 Completeness details of the optimized enumeration

The code enumerates integer count vectors recursively by component, maintaining partial children. For each rectangle, the larger of the two row parts must be searchable in both width parts in the appropriate pure or mixed child; therefore both widths are bounded by $U_r(\max(a,h-a))$. This gives the initial interval
$$\max(0,w-U_r(\max(a,h-a)))\le b\le\min(w,U_r(\max(a,h-a))).$$
The row-capacity inequalities above only narrow this interval. The independently checked pair and triple bounds can further narrow it when a previously processed child component is present. Their application is solely to a contained subgraph.

A useful relaxation for unprocessed rectangles is as follows. If a future rectangle has dimensions $(p,w)$, then every feasible mixed child row has width at least $m=\max(0,w-U_r(\lceil p/2\rceil))$. Indeed, both width parts of a feasible cut are at most $U_r(\max(a,p-a))$, itself no greater than $U_r(\lceil p/2\rceil)$ by restriction. Clone the future shared column vertices independently for each row, keep only $m$ possibilities per row, and append these stars to the fixed mixed child. This graph relaxes every possible mixed child completion; a violation of a necessary bound on it excludes all completions.

When only singleton-row rectangles remain, the $j$ largest remaining row widths must fit their contribution to the common mixed child plus the best possible division of the remaining $j$ rows between the two pure children. Thus their degree sum is at most
$$R_{G_1,r}(j)+\max_{0\le k\le j}\{R_{G_0,r}(k)+R_{G_2,r}(j-k)\}.$$
This is the singleton batch screen in the recursive verifier. The column enumeration for a singleton row proceeds so that the mixed degree increases; once that partial mixed state is proved impossible, restriction shows that all subsequent mixed widths in that enumeration are impossible too. Pure-child failures alone do not justify breaking the loop.

The canonical key sorts the nonempty rectangles after transposing each so that the smaller dimension comes first. Every negative cache key has at most ten components and total smaller-shore dimension at most ten, and each encoded dimension pair occupies twelve bits, fitting in a 128-bit unsigned integer. The verifier checks the data-file format, exact identifier coverage, uniqueness, and the strict decrease of pair count for every monotonic reduction. These representational choices are not extra assumptions about the game.

## 4. Computed exclusion at 420

The first test must admit both pure children and both components of its mixed child at the eight-test frontier. Choose a representative with the smaller selected row count $h\le5$. With $x$ one of the component widths we need both $x$ and $420-x$ at most $U_8(10-h)$, and likewise at most $U_8(h)$ when $h>0$. Direct integer enumeration gives exactly these 83 raw classes:
- $h=3$: $206\le x\le214$;
- $h=4$: $195\le x\le225$;
- $h=5$: $189\le x\le231$.

For $h=5$ the complementary classes $x$ and $420-x$ are identified. Every representative mixed state must fail in eight remaining tests. For every possible second test the independently written root-coverage program finds either a direct seven-test necessary-bound violation in a child or a subgraph belonging to a checked seven-test negative claim. It counts 465,370 direct exclusions and 19,225 negative-child obligation uses, with 11,985 distinct seven-test obligations and none missing.

The negative-claim data comprise 908,983 states. For every nonminimal claim the independent monotonicity checker finds a strictly smaller contained claim of the same budget, obtained by deleting a row, column or component and recanonicalizing. Since area decreases strictly, induction reduces all claims to the listed minimum states.

| Tests remaining | Claims | Minimum states checked |
|---:|---:|---:|
| 4 | 127,577 | 24,931 |
| 5 | 657,933 | 95,577 |
| 6 | 106,019 | 20,195 |
| 7 | 17,454 | 11,338 |
| Total | 908,983 | 152,041 |

The four- and five-test layers were independently recursively replayed. The six-test layer was independently replayed using earlier full audited layers and safe monotone dominance. The last layer combined the independent recursive checker with an accelerated optimistic pass using the audited pair, triple and four-rectangle bounds, followed by independent recursive checks of the eleven residual cases. Coverage of every minimum identifier was checked exactly. Thus the negative obligations in the root-coverage proof are justified, and no strategy for $K_{10,420}$ exists with nine tests.

## 5. Positive strategy

The accompanying labelled strategy identifies every one of the $10\cdot419=4190$ possible ordered defective pairs. The direct replay distribution of terminal depths is one at depth seven, 89 at depth eight and 4100 at depth nine. The explicit strategy is also encoded in Lean; the verified theorem states that one decision tree identifies every pair in the full 10-by-419 rectangle within nine tests. The Lean kernel checks the finite certificate with no additional axioms. Combined with Section 4 and restriction, this establishes $n(9,10)=419$. 

## 6. Trust boundary and reproduction

The proof is computer-assisted, not a fully kernel-checked upper theorem. It uses exact integer arithmetic, the mathematical rules above and the published certified frontiers. The positive theorem and the general labelled three-way recurrence and labelled rectangle decomposition have Lean-checked proofs; the full negative certificate, prunings and quotient are not yet formalized. No human peer review has yet been obtained.

The accompanying package contains the code, compressed claim files, explicit positive trees, validation sources and receipts. Run `lean/verify.sh` using Lean 4.19.0, and `verify-upper.sh` using C++17 and Python 3 with NumPy. The latter creates its own temporary directory, reconstructs and hashes datasets, validates all extra lookup bounds, replays each level before importing that level's negative claims, and checks the root coverage. A clean replay of the bundled upper verifier completed with exit status zero in approximately 739 seconds using eight worker processes on x86-64, GCC 14.2.0, Python 3.12.16 and NumPy 2.3.5. The fresh bundled Lean replay also exited zero. The included logs record the complete scope. This is a public research snapshot rather than a peer-reviewed paper or an assertion of priority.

## References

[1] F. Karpelevitch, *Certified exact bounds for adaptive quantitative group testing with two defectives*, arXiv:2609.38489v1 (2026), especially Sections 2–3 and Table C.1. https://arxiv.org/abs/2609.38489

[2] F. Karpelevitch, *Quantitative group testing with a fixed shore: sharp asymptotics and exact formulas*, arXiv:2611.09076v2 (2026). https://arxiv.org/abs/2611.09076

The proof uses the certified finite frontiers in [1] as an external mathematical input and does not claim to reproduce that paper's proof of those frontiers in Lean.
