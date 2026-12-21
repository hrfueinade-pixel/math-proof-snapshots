# Uniform convergence for subtract 2, divide by 2 or 3

In normal-play i-Mark with subtraction by 2 and exact division by 2 or 3,
every guess sequence agrees with the real Sprague–Grundy values by
position `N+35`, where `N` is the last position in the seed.
A guess uses its own value for the subtraction follower and the true
values for the division followers. This is an upper bound, not a claim
that 35 is optimal.

[Nivasch–Rubinstein, Table 1](https://arxiv.org/html/2503.23196v1#S4)
lists the experimental value 14 and no proven bound for this game.
[Their algorithm](https://arxiv.org/html/2503.23196v1#S2.SS1) now applies
unconditionally to this case. No claim of priority is made.

## Proof

**Odd heaps.** Every legal move from an odd heap stays odd and switches
the residue from 1 to 3 modulo 4, or from 3 to 1. This is immediate for
subtraction by 2; dividing by 3 has the same effect because 3 is its own
inverse modulo 4. The only terminal odd heap is 1, so induction gives
Grundy value zero on precisely the odd heaps congruent to 1 modulo 4.
At `12k+3`, division by 3 reaches `4k+1`, a zero. Thus all guesses are
positive there. At `12k+5` the only move is subtraction, so all guesses
are zero. The odd reset gap is at most 12.

**Even heaps.** At `16k+2`, division by 2 reaches `8k+1`, a zero.
All guesses there are positive. The true value at `8k+2` is positive
because dividing by 2 reaches the zero `4k+1`. If `k ≠ 2 mod 3`,
then `16k+4` is not divisible by 3. Its two followers are
`16k+2` and `8k+2`, both with positive values in the relevant update,
so each guess becomes zero. These even resets lie at residues 4 and 20
modulo 48 (gaps 16 and 32).

Choose the first reset of each parity at or above `N+4`, so both of its
forcing updates are beyond the seed. The even reset is at most `N+35`
and the odd one at most `N+15`. Once a class agrees, each update within
the class preserves agreement because its division values are exact.

## Verification and exact solver

`Parity.lean` imports the actual well-founded game defined in the
adjacent coprime-stride package but does not use or assume coprimality.
`IMark223.converge223` proves the stated bound for every seed and every
consistent guess, with only standard axioms. Run `sh verify.sh` using
Lean 4.19.0 and Python 3. No `native_decide` is used for the bound.

Run `python3 solve.py --check 1000000000000000000` for an executable
solver and an independent check against the direct recurrence on
positions 0 through 20,000. To compute a suffix of length 37 ending at
`m`, seed two arbitrary guesses starting at `m-72`. At most 35 positions
after the second guess, all values are exact. For any legal division
of a position in this window, its follower lies in the exact suffix
ending at `floor(m/d)`, with `d=2` or 3. Memoize these suffixes.
The right endpoints are all of the form `floor(n/(2^i 3^j))`;
there are `O((log n)^2)` of them, each requiring constant arithmetic
work and space for fixed divisors. The solver code and complexity
argument are not formalized in Lean.


Research snapshot; AI-assisted work. No claim of priority or peer review.
