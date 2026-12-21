# Uniform convergence for the remaining i-Mark({1},D) games

**Theorem.** Let D be any finite divisor set containing 2 and 3, and suppose no even d in D is 0 or 4 modulo 6. Then i-Mark({1},D) has uniform convergence. Together with the residue-pair criterion in [the companion note](RESIDUE-PAIR.md), this covers every finite **nonempty** D. The claim is for subtraction by 1 only. Convergence is as in [Nivasch and Rubinstein, §2](https://arxiv.org/html/2503.23196v1#S2); their polynomial-time exact algorithm then applies for every fixed nonempty D. This note gives the hand proof and a Python replay of the fixed forcing certificate. See the [main README](README.md) for the complete Lean formalization and verification status. No priority claim is made.

Write P for zero Grundy value and N for positive value. A positive position is P precisely when all its followers are N. In particular any move rules out P at both ends.

## Local implication

Put B=3780M for a natural number M and use (d,k) for the position B/d+k. The candidate offsets are T={86,89,95,96,110,111,113,114}. There are eight positions at which we must know that the only divisors legal are the ones among 2 and 3: (1,87), (1,89), (1,96), (1,111), (1,114), (3,31), (6,17), and (6,19). These are the only *exhaustive* follower checks below. Assume temporarily that no added divisor acts at these eight positions.

Suppose all (1,t), t in T, are N. The table reaches a contradiction. All coordinates are positive, including when M=0. For sources in the table, subtraction and division by 2 or 3 are exact under the coordinate interpretation: the relevant coefficients B/d are multiples of 6. When the table says "other children" or "sole child", subtraction and the listed divisions are exhaustive by the temporary assumption.

| Position | Status | Reason |
| --- | --- | --- |
| (1,88) | P | Sole child of N at (1,89). |
| (3,37) | P | Child of N at (1,111), whose only other child (1,110) is N. |
| (3,38) | N | Moves to P at (3,37) by subtraction. |
| (1,87) | N | Child by subtraction of P at (1,88). |
| (2,57) | P | Child of N at (1,114), whose only other children are N at (1,113) and (3,38). |
| (6,19) | N | Child by division by 3 of P at (2,57). |
| (6,18) | P | Sole child of N at (6,19). |
| (3,29) | P | Child of N at (1,87), whose only other child (1,86) is N. |
| (3,30) | N | Moves to P at (3,29) by subtraction. |
| (3,31) | P | Sole child (3,30) is N. |
| (3,32) | N | Moves to P at (3,31) by subtraction. |
| (6,17) | N | Child by subtraction of P at (6,18). |
| (2,48) | P | Child of N at (1,96), whose only other children are N at (1,95) and (3,32). |
| (6,16) | N | Child by division by 3 of P at (2,48). |
| (6,17) | P | Sole child (6,16) is N, contradicting the earlier N. |

Thus some m=B+t for t in T is P.

## Arithmetic lifting to every extra divisor

We also want the eight possible reset positions 2(B+t)+1 to have no divisions at all. These are all odd and are nonzero modulo 3. The sixteen protected positions (eight exhaustive follower checks and eight resets) have forms cM+k:

    c=630:   k=17,19
    c=1260:  k=31
    c=3780:  k=87,89,96,111,114
    c=7560:  k=173,179,191,193,221,223,227,229

Every element e of D other than 2 and 3 has a divisor from {5,7,8,9} or a prime divisor >=11. Indeed, if e has no prime factor >=5 then it is of the form 2^a 3^b. The mixed case is even and divisible by 3, hence excluded. Pure powers of 2 must be at least 8 since 4 is excluded, and pure powers of 3 other than 3 are divisible by 9.

* All sixteen forms avoid divisibility by 5, 7 and 9, since the coefficients are divisible by each of these and the corresponding constants are not.
* All avoid divisibility by 8 when M is odd: the only even constants are 96 and 114, both with c=3780 congruent to 4 mod 8; the other forms are odd.
* All avoid 11 when M=0 modulo 11 and 13 when M=2 modulo 13, by substitution into the displayed forms.
* For each prime p>=17 chosen to cover some added divisor, each linear form forbids only one residue modulo p since its coefficient is invertible. There are sixteen forms, strictly fewer than p, so a safe residue exists.

Choose one such covering divisor or prime per e. By CRT, the conditions on M are simultaneous along a progression modulo P=2*11*13 times the product of distinct chosen primes >=17. No added divisor divides any protected position in this progression. The temporary assumption for the local inference is met; its winning reset at 2m+1 has subtraction only.

## Uniform bound

Given a seed s>=0, choose the first nonnegative M in the progression with 7560M+172>s, so 2m>s for any m=B+t supplied by the local inference. At 2m any guess uses the real value G(m)=0 among its division options, so must become positive. At 2m+1 every guess is zero since the only move is subtraction. From there onward all guesses agree with the real game. This holds regardless of extra divisions at 2m.

Normalize the progression's first term to 0<=M0<P. If M=M0 the reset time minus s is at most 7560(P-1)+229. Otherwise M-P was ineligible so 7560(M-P)+172<=s. The reset time minus s is then at most 7560P+57. This latter expression also bounds the first case, giving a uniform additive bound for all seeds. This is not claimed sharp.

For completeness, outside this note's hypotheses, the companion criterion covers all nonempty D: choose d=2 when 2 is present but 3 absent, d=3 when 3 is present but 2 absent, any d when both absent, and an even d congruent to 0 or 4 modulo 6 when both are present and such a d exists.

Run `python3 -B -S verify.py` for a solver-free replay of the fifteen local inferences, the exhaustive-source/reset list, and the arithmetic checks. The CRT and additive-bound arguments are as above, not empirical. Empty D is intentionally excluded: pure subtraction by 1 has persistent opposite phases of guessed parity and no convergence in this sense.
