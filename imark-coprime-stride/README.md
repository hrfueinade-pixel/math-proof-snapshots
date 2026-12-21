# Uniform i-Mark convergence with a coprime subtraction stride

**Theorem.** For every positive integer s and nonempty finite D of divisors
at least 2 such that gcd(s,d)=1 for every d in D, the game i-Mark({s},D)
has uniform seed convergence. The subtraction move is n -> n-s whenever
n>=s. Guess recurrences use the true division followers. This includes
agreement from every seed block of s guesses, not just the zero residue.

Write L=lcm(D). For each class r modulo s, and each seed ending at
position N, we construct a reset in class r at a positive bounded distance
above N. A reset forces equality regardless of the preceding guess in
that class. Equality persists in the class, since the exact division
follower values are already fed to both recurrences. The maximum delay
over the s classes is therefore a global bound. Use sufficiently positive
witness parameters below to keep every subtraction source >=s.

## Easy branch

Use the residue-pair criterion from the subtract-1 proof: if D contains d
with (2 in D => d even) and (3 in D => d != 2 mod 3), there is a residue a
modulo L such that none of a+1, da+1, d(a+1)+1 is divisible by any e in D.

By CRT choose n congruent to sa modulo L and to d^(-1)r modulo s.
The modulus of the joint progression is sL. Then n+s, dn+s and
d(n+s)+s have no division moves: modulo each e their residues are s times
the original three forms, and s is a unit. The only follower of n+s is n;
thus at least one b of n,n+s has Grundy value zero. At db both recurrences
are positive because division by d leads to b. At db+s both are zero,
by subtraction alone. And db+s is congruent to r modulo s.
Taking the first n in the progression above max(N/d,s) gives a bound
of dsL+(2d+1)s on the reset delay.

## Hard branch

In the remaining case 2,3 belong to D and every even member is 2 mod 3.
Use the subtract-1 hard certificate and choose a safe M, so the protected
forms with B=3780M have exactly the legal divisions by members of D
required by the certificate. Write A0=105M, so B=36A0.

Choose A congruent to s A0 modulo L and to 72^(-1)r modulo s. Both CRT
conditions are possible, since gcd(s,L)=1 and 2,3 in D imply gcd(s,72)=1.
Replace every position of the certificate with coordinates (f,k) by
36A/f + ks (the coordinate divisors f are 1,2,3,6). This respects all
subtractions (now by s) and the indicated divisions (still by 2 or 3).
Indeed 36A/f is always a multiple of 6, and the original exact offsets
divide as before whenever the table calls for a division. More strongly,
each transformed position is congruent modulo L to s times its original
position. Thus all legal-divisor sets, including the exhaustive follower
checks and the bottleneck resets, are identical to those in the original
certificate. The same 15 inferences force some b=36A+ks to have Grundy
value zero, where k belongs to {86,89,95,96,110,111,113,114}.

At 2b both recurrences are positive, using the true zero follower b.
At 2b+s both are zero by subtraction alone. This reset is congruent to
72A = r modulo s. Taking the first A in the progression above
max(N/72,s) gives a uniform bound 72sL+301s on the reset delay.

## Additional scope

This reasoning also proves classwise convergence on any residue r
for which the subset D0={d in D:gcd(s,d)=1} is nonempty and no other e
satisfies gcd(e,s) | r. All the transformed positions have residues
obtained from r by multiplication by units modulo s (in the hard case
the coordinate divisors are 1,2,3,6, all units). The excluded divisors
therefore cannot interfere at any guarded position. In particular every
unit residue class converges as soon as at least one divisor is coprime
to s. Conversely if no divisor is coprime to s, on the class r=1 mod s
division never occurs and the two phases of subtraction-only guessing
never merge. These remarks do not settle general nonunit classes.

## Verification

`ConcreteStride.lean` formally defines the normal-play game, including
the division-only positions below the subtraction stride. The theorem
`IMarkStride.uniform_coprime_iMark` proves permanent agreement after
a uniform additive delay for every seed, using only the standard Lean
axioms. The formal proof uses the product of the divisors in place of
the least common multiple, so its displayed witnesses need not be as
small as the hand proof's. The additional classwise scope above is
written only; the Lean theorem assumes every divisor is coprime to s.

Run `sh verify.sh` using Lean 4.19.0 and Python 3, with the adjacent
`imark-universal` directory from this repository. No Mathlib,
`sorry`, or `native_decide` is required. The optional independent
`python3 -B -S verify.py` replay checks the transported move sets and
reset residues on 3,250 inputs, and is not needed by the Lean proof.

The exact-polynomial-time consequence for fixed s,D follows by applying
[Nivasch–Rubinstein §2.1](https://arxiv.org/html/2503.23196v1#S2);
that algorithm's complexity is not formalized here. Their §3 theorem
handles s=1 and two divisors. This formalization reuses the
[all-divisor s=1 certificate](../imark-universal/README.md).
No priority claim is made.


Research snapshot; AI-assisted work. No claim of priority or peer review.
