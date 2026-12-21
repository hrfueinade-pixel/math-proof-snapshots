# Burning rakes with alternating gaps of 1 and 2

Take a path with gates at its endpoints and successive gates one and two edges
apart in alternation, starting with either gap. Attach a path of the same
height to each gate; the attached paths share no off-spine vertices. If the
resulting tree has N vertices, it can be burned in at most ⌈√N⌉ rounds.

This is an upper bound for this family, not an equality or a proof for arbitrary
trees, other alternating spacings, or paths with tails beyond their last gates.

## Check in Lean

With Lean 4.19.0 installed, run:

```sh
sh verify.sh
```

There are no dependencies beyond Lean. The endpoint is
`AlternatingRake.alternating_rake_burn_by_vertex_count`. Its input is
any round budget k with N ≤ k². `mem_rakeVertices` and `rakeVertices_nodup`
check the enumeration of the coordinate graph; `rakeVertices_length` checks
its size. `LegalBurn` starts with nothing burning, spreads fire along the
actual graph edges, permits at most one fresh ignition per round, and allows
no ignition only when spread has already reached every vertex.

## Proof at a glance

Cover the tree with distinct-radius balls from radii 0 through k−1.
Use tooth pairs in the middle band, shorten tall teeth with balls at their tips,
and either cover the spine directly or remove three teeth at a time for shorter
heights. Strong induction closes each recursive step with a smaller budget.
The small-height remainder uses 42 explicit covers checked by Lean's kernel.
Graph walks transfer each coordinate ball to the actual graph; a greedy
replacement for redundant ignitions turns the cover into a legal schedule.

The endpoint uses only Lean's standard axioms (propext, Classical.choice,
and Quot.sound). No `sorry`, `admit`, or `native_decide` is needed.

For comparison, Eichhorn, Zhang, and Zhukova treat [equal gap lengths](https://arxiv.org/abs/2612.17645).
The proof here treats alternating lengths 1 and 2 only. No priority claim
is made.

This work is AI-assisted. The proof is provided for review, without a peer-review or priority claim.
