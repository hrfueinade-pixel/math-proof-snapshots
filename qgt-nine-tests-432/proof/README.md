# Nine rows in nine quantitative tests

**Computer-assisted result. The maximum second shore is 432.**

There is exactly one hidden item in each shore. A test selects any subset of their disjoint union and returns the number of hidden items selected. Later tests may depend on previous counts. This note concerns worst-case identification with zero error.

## Verification

Run these commands from the unpacked directory. Python 3 is required. Full recomputation also uses a C++17 GNU compiler with 128-bit integer support. Keep assertions enabled.

    python3 replay.py
    python3 replay.py --full

The quick run simulates the 432 tree twice, checks the smaller positive trees and checks coverage of the saved negative log. A log alone is not a proof. The full run recompiles both searches and recomputes the exclusions, which can take several minutes or longer. There is no time cutoff in the packaged code. An interrupted computation gives no verdict for unprocessed cases. The supplied upper log was obtained from the same solver starting at 433, with later widths omitted. The packaged outer loop stops after 433.

## Lower bound

Label the rows 0 through 8 and columns 9 through 440. In strategy432.json each key is a previous sequence of answers, starting with the empty string. Its value is the pool to test. Stop at an absent key. Decode by the unique pair producing that history. The tree has 3,237 pools. Exactly 49 pairs take eight tests and 3,839 take nine. The longest path has length nine.

The first test takes three rows and 217 columns. Answers zero and two give K(6,215) and K(3,217). Answer one leaves K(6,217) and K(3,215) as disjoint alternatives. In these two components take (2,101) and (3,121), respectively, with the row count first. This gives

| History | Remaining disjoint rectangles |
|---|---|
| 10 | (4,116) |
| 11 | (4,101), (3,94), (2,116) |
| 12 | (3,121), (2,101) |

In 11 take (2,49), (3,58), (0,53) in the displayed order. The labelled file specifies every continuation. The construction gains capacity by splitting the six-row group while leaving the three-row group intact.

verifymore.py simulates each hidden pair and rejects duplicate terminal histories. check_partition.py instead recursively partitions the full set of two-bit masks by popcount of intersection with each pool. Both check depths, labels and coverage without consulting the search or any capacity table. To regenerate the labelled file from its compact moves use python3 buildcombined.py 432 c3.moves.

## Upper bound

Write U_r(h) for a width cap on an h-row rectangle in r tests. The caps used below come from the complete bipartite table of Fedor Karpelevitch, [Theorem 3.2 and Table C.1](https://arxiv.org/html/2609.38489v1). The included table computation checks the needed entries from smaller budgets. We use Aigner's star inequality as presented by Karpelevitch in [Section 2.2](https://arxiv.org/html/2611.09076v2). A counting argument is given below. The argument makes no priority claim.

Suppose 433 columns are possible. Complementing every item in the first pool exchanges answers zero and two. Thus the selected row count a can be taken at most four. Put b = 9 − a and let x be the number of selected columns. Both x and 433 − x must fit U_8(b), because the b rows appear paired with each side in one of the answers. For b = 9, 8, 7 these caps are 198, 206, 214, respectively, too small even when doubled. The remaining possibilities are

| a | b | x | Count |
|---|---|---|---|
| 3 | 6 | 208 through 225 | 18 |
| 4 | 5 | 202 through 231 | 30 |

In each case answer one requires K(a,433−x) plus K(b,x) in eight tests. upper433.cpp rejects all 48. Each output line lists CPU seconds, width, a, x, and verdict (zero means rejected). This suffices even without testing the other two branches. Restricting a strategy to fewer columns preserves solvability, so every larger width is excluded too.

### Why the search covers every test

The current graph consists of vertex-disjoint complete bipartite components. Its edges are the hidden pairs still possible. For each component (h,w), choose u rows and v columns. The three children receive

| Answer | Rectangles contributed |
|---|---|
| 0 | (h−u,w−v) |
| 1 | (h−u,v) and (u,w−v) |
| 2 | (u,v) |

Zero parts are deleted. Each child again has disjoint components. Within a component labels are interchangeable and its shores can be reversed, since a test is any vertex subset. Thus enumeration of counts suffices. Only the first component's row choice is restricted to at most half, by complementing the entire test. With r child tests left, both column widths fit U_r(max(u,h−u)) by restricting to the larger row part in the appropriate outcomes.

The algorithm rejects a node only when a necessary condition fails or every cut fails. Each partial child must be solvable by deleting the other components. Memoization is by budget and sorted independently transposed components. Nonempty components have height at most nine and width below 256 in the encoded search, giving one 12-bit digit each, at most nine digits in a 128-bit key. Hash collisions are resolved by full key equality. Positive returns on a lone rectangle passing the screens are optimistic. False positives there can only weaken rejection. Empty and zero-test cases are covered by the same bounds. At zero tests the total count is at most one.

### Necessary conditions

1. **Crossed rectangles.** For two components (a,x),(b,y) in an r-test state, let X = min(x,U_r(b)), Y = min(y,U_r(a)). Their sum must be at most U_(r+1)(a+b). Otherwise test a rows and Y columns in (a+b,X+Y). Its mixed child is the given pair restricted to widths X,Y. Its pure children (a,Y),(b,X) have certified strategies. This contradicts the larger cap. The code uses this only at child budgets three through seven.

2. **Row counts.** For g specified rows, at most P_r(g) = sum over j of binomial(r,j) min(g,2^j) pairs can be distinguished. Pad short paths to r answers. Fix the set of j positions whose answers differ from one. There are at most 2^j strings. For each fixed row there is also at most one such string, since at these positions membership of the row in the current pool determines whether the count is zero or two. Summing proves the formula. Consequently the sum of any i largest row widths cannot exceed P_r(i).

3. **Unfinished mixed child.** For an unassigned (p,q), both column parts fit U_r(ceil(p/2)). Each mixed row therefore has width at least max(0,q−U_r(ceil(p/2))). Replace each such row by an independent star of this width. A strategy transfers by testing copies of a column together, then deleting excess leaves. The existence of a solution to the completed child implies these optimistic stars pass the checks.

4. **Capacity shared among answers.** In a partial child D let R_D(j) be the minimum over i, including zero, of P_r(i+j) minus the sum of its i widest rows. This bounds the total width of j additional stars. For any j remaining stars of total width L, let k centers be outside the pool. Each star's leaves distribute between the mixed child and exactly one pure child. Hence

       L <= R_1(j) + max over 0 <= k <= j of [R_0(k)+R_2(j−k)].

   Zero widths are allowed by monotonicity. This is checked for prefixes of the remaining stars. R_D(1) also bounds the width sent individually to a pure child.

5. **Star enumeration order.** For each center choice, enumerate in increasing mixed width. If the mixed part already fails, every larger mixed part contains it by restriction. At the last star it suffices to try the smallest mixed width that passes the pure checks. If its mixed child fails, no later width works. None of these uses sufficiency of star majorization.

### Local check of table inputs

table.cpp proceeds in increasing budget and then height. One row has width 2^r by binary search and binary counting. At zero and one tests the per-row binary upper bound suffices. For every nontrivial height at budgets two through eight the code tries the first width above the table entry directly through Engine::go, bypassing the cap on the root being tested. The exceptional (2,256) at eight tests violates P_8(2)=511. If the tested width is smaller than the height, transposition gives the already checked smaller-height upper bound. A diagonal failure is tested explicitly. At the child budget immediately below the current target, the crossed-rectangle rule is disabled for height sums at least the target height. Thus it never assumes the result being proved. The memo for this budget is reset for each new target. Lower-budget checks use only previous results.

table.moves supplies complete strategies for the 33 normalized nontrivial positive entries from two through seven tests. verifytable.py replays 7,476 labelled pairs. One-row strategies and transposition give the other needed positives. No positive capacity at budget eight is needed in the negative proof. Earlier numerical estimates and incomplete searches are unnecessary for this result.

This is a computational proof with source and replay data. It has not been formalized in a proof assistant or externally peer reviewed.
