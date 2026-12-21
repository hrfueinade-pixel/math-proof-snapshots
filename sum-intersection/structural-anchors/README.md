# Structural restrictions on small members of sum-intersecting families

**Anonymous research note (December 2026).** Written mathematical arguments and exact finite verifiers; not an end-to-end Lean proof, not a solution of the general conjecture, and no claim of priority. AI-assisted research. We use repeated summands and allow self-intersection, as in [Berger and Mani, arXiv:2304.14167](https://arxiv.org/abs/2304.14167). The separately published finite-case theorem is [paper.md](../paper.md).

## Theorem

Let F ⊆ 2^[n] be sum-intersecting, with repeated summands and self-intersections allowed. If |F| > 2^(n−2), then F has no member of size at most three and at most one member of size four. That possible four-member anchor must be {a,2a,4a,8a}. More generally, any member A of F with at most two inclusion-minimal Schur supports inside A implies the quarter bound, with no limit on |A|.

### Complementary trace-pair lemma

Fix anchor ground set A ⊆ [n], a set W of traces on A known to include F's possible traces, and k=|A|. For B⊆[n] minus A let X_B={T⊆A:T∪B∈F}. If B^c denotes the complement in the outside coordinates, no x∈X_B and y∈X_B^c can have sum-free x∩y. If q disjoint pairs (u,v) of distinct masks in W have sum-free intersections, then for each such pair at most two of the four occurrences u,v in the two fibers are possible: u∈X_B forbids v∈X_B^c, and v∈X_B forbids u∈X_B^c. Hence |X_B|+|X_B^c|≤2|W|−2q. Summing over all B and dividing by two (also works when there are no outside coordinates) gives the quarter bound whenever |W|−q≤2^(k−2). One can generally use a matching in the bipartite double of the trace conflict graph instead: a matching of size m yields cap 2|W|−m independently of symmetric pairing.

### Anchors with at most two minimal Schur supports

If A∈F, take W equal to the traces containing any Schur support of A. For one inclusion-minimal support U, all traces contain U and immediately yield |F|≤2^(n−|U|)≤2^(n−2). With two incomparable minimal supports U,V, a trace containing U alone and a trace containing V alone conflict. Pair off the smaller such class into the larger. Writing b for the number containing both and x,y for the counts of the two one-only classes, the trace budget becomes |W|−min(x,y)=b+max(x,y)=max(2^(k−|U|),2^(k−|V|))≤2^(k−2). If there are no supports then A itself sum-free and cannot belong to F.

### Four-element anchor classification

For 3 or fewer members in A, there are at most two inclusion-minimal supports: doubling links form paths, and a 3-support is minimal only if it contains no such link. For four ordered values a<b<c<d, any distinct-summand support has largest element c or d. If two different such triples occur, one must be abc, the other acd or bcd (all pair sums of {a,b,c} distinct; abd is impossible if abc occurs). To be minimal, neither triple can contain a doubling pair. If they are abc and acd, the only pair not contained in either is bd; d=2b and d=a+c with c=a+b force b=2a, contradicting minimality of abc. If they are abc and bcd, the only possible additional minimal pair ad is impossible since d=b+c=a+2b>2a. Thus at least three minimal supports means at least two doubling pairs. Three pairs force the 4-vertex path, i.e. a full doubling chain, whose independence number is 2 so no minimal triple. With exactly two pairs, disjoint pairs meet every three-subset in a whole pair, precluding minimal triples. Two adjacent pairs give {a,2a},{2a,4a}; to avoid them a triple must be {a,4a,x}, forcing x=3a or 5a, and these are the only possibilities. On the ordered coordinates (a,2a,4a,x), the edge masks are 3,6,13, with low bit first. All winning masks are 3,6,7,11,13,14,15. Three disjoint conflict pairs are (3,14),(6,11),(7,13), giving |W|−q=7−3=4. This proves the stated bound unless the anchor is the 4-chain.

For comparison, the lone-chain trace test alone fails just slightly. Winning masks are 3,6,7,11,12,13,14,15. Mask 15 is isolated from conflict, and both fibers can include it while one fiber contains all winning masks, yielding target violation 9>8 for this isolated local relaxation. This is not a counterexample to the original conjecture. Any actual all-winning fiber is indexed by an outside subset that is nonsumfree, because winning traces 3 and 12 are disjoint. The collection of such fiber indices is itself sum-intersecting, by using trace 3 on one and 12 on the other. Exploiting this fact might close the last chain-anchor case.

### Two four-chains suffice

Disjoint chain anchors force independently winning traces on the two 4-sets; each offers 8 of 16 masks, giving probability ≤1/4. Overlapping distinct chains share an odd core and differ by d powers of two, 1≤d≤3. Label the union increasingly as a chain of k=4+d, bit 0 lowest. Its only Schur supports are adjacent-bit pairs, since a sum of two distinct powers of two cannot be a power of two. The permitted W requires a winning trace on both the first four and last four positions. The following W counts and disjoint pair lists give the exact needed cap |W|−q=2^(k−2):
- d=1: |W|=13. Pairs (6,12),(7,13),(14,27),(22,28),(23,29).
- d=2: |W|=21. Pairs (12,27),(13,51),(14,59),(28,54),(29,55).
- d=3: |W|=34. Pairs (27,54),(28,51).

The lists can be verified by integer arithmetic, counting W as follows:
```python
def win(z): return (z & (z >> 1)) != 0
for d,count,pairs in [
    (1,13,[(6,12),(7,13),(14,27),(22,28),(23,29)]),
    (2,21,[(12,27),(13,51),(14,59),(28,54),(29,55)]),
    (3,34,[(27,54),(28,51)]),
]:
    W={x for x in range(1<<(4+d)) if win(x&15) and win(x>>d)}
    endpoints=[x for p in pairs for x in p]
    assert len(W)==count
    assert set(endpoints)<=W and len(set(endpoints))==2*len(pairs)
    assert all(not win(x&y) for x,y in pairs)
    assert len(W)-len(pairs)==1<<(2+d)
```
The displayed Python checks reproduce the finite matching witness.



## Five-element members

**Theorem.** Let F be a sum-intersecting family on [n], with repeated summands and self-intersections allowed. Suppose it contains a member A of size five. Encode the inclusion-minimal Schur supports in A by bit masks (ordered increasing, bit zero smallest). Unless this support pattern belongs to the following list of 23, |F| <= 2^(n-2). In particular a five-element member with at most one doubling pair is sufficient. The exceptional list is precisely the realizable patterns for which the complementary-fiber matching relaxation fails to prove the quarter bound; it does NOT claim actual counterexamples.

- 3,6,12: trace cap 18 (target 16); witness A=1,2,4,8,11.
- 3,6,20: trace cap 18 (target 16); witness A=2,4,8,9,16.
- 3,10,20: trace cap 18 (target 16); witness A=2,4,7,8,14.
- 5,10,20: trace cap 18 (target 16); witness A=3,4,6,8,12.
- 3,6,13,20: trace cap 18 (target 16); witness A=1,2,4,5,8.
- 3,10,13,20: trace cap 19 (target 16); witness A=1,2,3,4,6.
- 3,6,24: trace cap 18 (target 16); witness A=1,2,4,6,12.
- 3,10,24: trace cap 18 (target 16); witness A=2,4,5,8,16.
- 5,10,24: trace cap 18 (target 16); witness A=2,3,4,6,12.
- 3,12,24: trace cap 18 (target 16); witness A=1,2,3,6,12.
- 5,12,24: trace cap 18 (target 16); witness A=2,3,4,8,16.
- 6,12,24: trace cap 18 (target 16); witness A=1,3,6,12,24.
- 3,6,12,24: trace cap 20 (target 16); witness A=1,2,4,8,16.
- 3,6,13,24: trace cap 19 (target 16); witness A=1,2,4,5,10.
- 3,10,13,24: trace cap 18 (target 16); witness A=1,2,3,4,8.
- 3,6,12,25: trace cap 18 (target 16); witness A=1,2,4,8,9.
- 3,6,20,25: trace cap 18 (target 16); witness A=1,2,4,7,8.
- 3,10,20,25: trace cap 19 (target 16); witness A=2,4,5,8,10.
- 5,10,20,25: trace cap 19 (target 16); witness A=2,3,4,6,8.
- 3,14,20,25: trace cap 17 (target 16); witness A=1,2,3,5,6.
- 3,10,13,22,25: trace cap 17 (target 16); witness A=1,2,3,4,5.
- 3,6,12,26: trace cap 18 (target 16); witness A=1,2,4,8,10.
- 3,6,20,26: trace cap 18 (target 16); witness A=1,2,4,6,8.

## Proof
Use the complementary trace-pair argument above. For A of size five let E be its minimal Schur supports and W the masks containing some e in E. The two fibers indexed by outside complements can together contain at most 2|W|-m, where m is maximum matching size in the bipartite graph on two copies of W, connecting u,v exactly when their intersection contains no support. Every matched pair contributes at most one selected vertex, so a bound <=16 implies the quarter result by summing over complementary pairs (including the self-complement outside-empty case).

Enumerate all subsets of the 20 potential supports (10 pairs and 10 triples). Necessary conditions: minimality, each vertex is in at most one outgoing and one incoming doubling pair (strictly increasing ordered A); for two different triples with a common largest vertex, their two lower pairs are incomparable in coordinatewise order, because strict inequalities A_i<A_j force strict pair-sum comparisons. Exactly 666 nonempty patterns obey these conditions; 523 pass the matching cap and 143 fail, with 79 having two, 62 three, and 2 four doubling pairs. Therefore the simple <=1 doubling theorem needs no realizability check.

To sharpen the 143 to the exact 23, write A_i=d_0+...+d_i, all five gaps positive. A support corresponds to a homogeneous integer equation in d (for x+y=z where x=y on pair supports). Matrix M stacks these required equations. Any potential support absent and not containing an existing smaller support must not be forced by rowspace(M), checked by exact rank increase. Also M d=0 must meet the strict positive orthant. The exact check enumerates all nonempty coordinate subsets S; an extreme ray of the nonnegative kernel cone has positive entries exactly on some S and dim ker(M_S)=1. Conversely any positive nullvector on such an S is an extreme ray. For necessity, a strictly positive nullvector lies in the cone generated by extreme rays (normalize by sum=1 and use the convex hull of vertices of this bounded polytope). For sufficiency, sum one ray for every coordinate covered. Nullvectors on each S are signed cofactors of k-1 independent rows, verified by integer determinants. Both necessary conditions are independently sufficient for feasibility: the positive part of the kernel is relatively open, and finitely many non-forced absent equations are proper hyperplanes, so some rational positive vector avoids all, and scaling gives distinct positive integer A. The concrete witnesses above also certify feasibility without reliance on that sufficiency argument. Exactly 23 failing patterns survive. This does not solve the lone four-chain or prove the general conjecture.



The finite check is in [five-anchor-check.js](five-anchor-check.js). Run with Node.js; it has no dependencies. It checks 666 necessary patterns, 523 of which meet the quarter bound directly, and 23 realizable failures of the local matching relaxation. The 23 ordered support patterns collapse under relabeling to eight abstract support types; arithmetic relations with the outside may still differ.

## Three-intersection restriction for small members

**Theorem (written plus exact finite replay, not Lean):** A sum-intersecting family F on [n] with |F|>2^(n−2) has its distinct members of sizes four or five pairwise intersecting in at least THREE elements. This is nontrivial: two small anchors can validly share exactly one doubling pair, e.g. {1,2,4,8,11} and {1,2,6,12,24}. There is at most one 4-anchor by the four-element classification above. It must be a full doubling chain. All five-anchors must be among eight exceptional abstract hypergraph types listed above.

Proof: Suppose two of those anchors A,B intersect in exactly 2, which by sum-intersection must form a doubling pair in both. U=A∪B has size k+l−2. Treat all choices of an internal doubling pair in each of the eight types and both possible alignments of the identified vertices. Every possible family trace on U lies in W (contains an internal support on both A and B). Two traces conflict if their intersection is entirely within either anchor and contains no minimal support in either. Such intersections are genuinely sum-free, regardless of cross-anchor Schur relations. Complementary outside-fiber matching gives 2|W|−m≤2^(|U|−1) as sufficient for quarter bound. For 5+5 there are 598 abstract alignment cases, 562 checked matching witnesses meet cap≤128. For 4+5 there are 138 cases, 128 meet cap≤64. For the other 36 and 10 respectively, the identification is arithmetically impossible for exactly two shared elements. Specifically, in each anchor the doubling-pair-connected component of the shared edge is a path, whose positive values are consecutive powers of two times a common base (one endpoint at each end, no cycle). Assign exponent 0 to the first shared element and exponent 1 to the other, relative to their ratio; if the first physical number is larger, invert exponent sign in both chains. This determines all exponent positions relative to the mutual pair. The exact verifier checks that in every leftover alignment these two relative exponent intervals overlap at MORE than two positions, forcing a third common value, contradiction. Thus every realizable two-overlap case gives quarter bound. The at-least-two condition alone is immediate from the definition; the at-least-three conclusion is the additional restriction. Both anchors may share any unknown outside mixed relations; proof ignores them safely.

The finite proof excludes only families containing such two small members, not all families. Next investigate whether 3-intersecting small anchors imply common Schur support or use upward closure and large families to find small anchors; avoid chasing numerical n. No public action. LTS exact target remains open and this requires conversion to accepted Lean for submission.



The independently runnable verifier is [three-intersection-check.js](three-intersection-check.js). It checks 598 five-plus-five and 138 four-plus-five abstract identifications along a common doubling pair, with all remaining failed matching cases infeasible by exponent alignment. The checks use exact finite integer operations. No floating-point optimization or numerical evidence is used in these verifiers.

## Scope

These results concern families containing small members. They do not establish that every dense family has such a member, nor do they establish the conjectured bound in the remaining exceptional cases. The conditional results complement, rather than replace, the already published exact finite cases.
