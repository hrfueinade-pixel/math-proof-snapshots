# Infinite endpoint-row obstructions to square tilings

Related to [MathOverflow 487157](https://mathoverflow.net/questions/487157/is-there-only-one-way-to-dissect-a-p-times-p-square-into-p-congruent-p-omi). These are two scoped, standalone Lean theorems, not a proof of the unrestricted prime-square conjecture. AI assistance was used in developing and checking the proofs. No priority or peer-review claim is made.

## Statements

Let n be odd and let the n-cell tile consist of two adjacent contiguous rows: a long row of n−d cells and a short row of d cells flush with one endpoint. We allow all rotations, reflections and translations that place the tile in the n×n lattice square.

- **d = 2:** no exact tiling for every odd n ≥ 9.
- **d = 3:** no exact tiling for every odd n ≥ 13.

In fact the Lean statements exclude partitions of a board repeated D times for every positive integer D. Ordinary tilings correspond to D = 1; clearing denominators takes any finite nonnegative rational fractional exact cover to this repeated-board formulation. The written argument also excludes real-valued fractional covers; the Lean theorems directly quantify integral multiplicities, not arbitrary real weights.

The width n−2 integral exclusions overlap other results in this repository. The width n−3 endpoint result handles prime sizes 13, 17, 19, 23, 29 and 31 below the earlier all-shapes long-width sufficient condition n > 36 for d=3. It does not exclude arbitrary width n−3 tiles or settle the remaining conjecture.

## Proof idea

Assign an integer weight to each board cell, symmetric under reflection and coordinate interchange. The weight depends on each coordinate's distance from the boundary and the parity of interior coordinates. There are five coordinate classes when d=2 and seven when d=3. Write n=9+2t and n=13+2t respectively, with t a nonnegative integer. The symmetric weight table is affine in t.

The total board weight is exactly 448+3432t in the first family and 78 in the second. Each legal tile's weight is a polynomial in t. There are 24 and 48 symbolic placement types respectively, with every coefficient nonpositive. Thus every legal placement has nonpositive weight for all t≥0. A cover of D copies would have total weight both positive and nonpositive, a contradiction.

[Endpoint.lean](Endpoint.lean) verifies the polynomial and sign calculations and weighted-cover contradiction. [Geometry.lean](Geometry.lean) proves the coordinate-class counts, adjacencies, slices and reflection symmetry. [Board.lean](Board.lean) connects them to actual lattice cells and all eight board symmetries. The Lean endpoints are `Endpoint.no_endpoint2` and `Endpoint.no_endpoint3`. [FinalCheck.lean](FinalCheck.lean) freshly imports and audits the actual theorem types.

## Boundaries of the method

Exact nonnegative rational fractional covers exist for (n,d) = (7,2), (9,3), and (11,3). They are supplied in [fractional-examples.json](fractional-examples.json) and do not imply integral tilings. The fractional relaxation cannot prove every case of the original conjecture.

## Reproduce

From the repository root with Lean 4.19.0 on PATH:

```sh
sh prime-square/verified-tiling/verify.sh endpoint
(cd prime-square/verified-tiling/endpoint && python3 verify.py)
```

Lean uses no Mathlib, no placeholders or native computation; ordinary kernel reduction and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) suffice. The wrapper copies sources to a fresh temporary directory. The independent standard-library Python verifier checks all 72 polynomial sign types exactly, checks direct enumerations at six sample sizes per family, and validates each rational cover. Sample enumerations serve as regression checks, not as a substitute for the general proof. See [Lean replay log](LEAN.log) and [integer replay log](INTEGER.log).
