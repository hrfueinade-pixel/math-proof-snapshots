# Symmetric and monotone path tiles in prime squares

**Research snapshot, December 2026.** Partial progress; no priority claim. The unrestricted conjecture remains open.

## Abstract
We prove that a prime-order square tiled by congruent connected polyominoes with any nontrivial rotational or reflection symmetry, or by congruent monotone path polyominoes, must be tiled by straight bars, even when rotations and reflections are both allowed. For symmetric tiles, comparing coordinate or diagonal marginals in a Laurent polynomial ring restricts all placements to at most two orientation types. For monotone paths, a finite-field moment aligns the tiles along a common diagonal axis; an order argument then finishes the proof.


Identify cells by their integer coordinates. A monotone path tile of size $n$ is a set of $n$ cells admitting an order with steps $(1,0)$ or $(0,1)$, up to a lattice isometry. Copies may be translated and acted on by any symmetry in $D_4$.
The question of whether an arbitrary connected tile of prime size can tile the corresponding prime-order square without being a bar was posed in [1]. Jandhyala [2] proves restricted results for arbitrary cell sets when the allowed copies differ only by translations and half-turns, or by translations and one fixed reflection. Here the restriction is on the shape of the tile rather than the allowed isometries. We give two shape criteria: nontrivial symmetry, and monotone paths.


## Centrally symmetric tiles
**Theorem.** 
Let $p$ be prime. If the $p\times p$ square is tiled by $p$ congruent centrally symmetric edge-connected $p$-cell polyominoes, permitting all rotations and reflections, then the tile is a straight bar.

**Proof.** 
The case $p=2$ follows from connectivity. For odd $p$, write $m=(p-1)/2$ and center both the board and the prototile $T$ at the origin. The center of $T$ is integral: the involution pairs all cells other than its unique fixed cell, which must exist because $p$ is odd.

In $R=\mathbb Z[t,t^{-1}]$, define
$
F(t)=\sum_{(x,y)\in T}t^x,\qquad
H(t)=\sum_{(x,y)\in T}t^y,\qquad
Q(t)=t^{-m}\Phi_p(t),
$
where $\Phi_p(t)=1+t+\cdots+t^{p-1}$. Both $F$ and $H$ are invariant under $t\mapsto t^{-1}$. Divide the placements into those preserving the coordinate axes and those swapping them, with counts $a,b$ respectively. Let $U_x,U_y$ be the sums of the monomials associated with horizontal and vertical translations for the first class; define $V_x,V_y$ analogously for the second. Then
$
\begin{aligned}
F U_x + H V_x &= pQ,\\
H U_y + F V_y &= pQ.
\end{aligned}
$
These are the horizontal and vertical projection equations, with orientation signs immaterial by symmetry.

The Laurent polynomial ring $R$ is a unique factorization domain. If $F,H$ share an irreducible factor, it divides $pQ$, hence is associated to $p$ or $\Phi_p$. The former remains prime in $R$ by reduction modulo $p$; the latter is irreducible by Eisenstein's criterion applied to $\Phi_p(t+1)$ and localization. If $p\mid F$, the nonnegative integer column counts total $p$, so all cells lie in a single column. Connectivity then makes $T$ a vertical bar. If $\Phi_p\mid F$, shift the minimum exponent of $F$ to zero. Because $T$ fits in the board up to an isometry, its horizontal span is at most $p-1$; the resulting polynomial has degree at most $p-1$, so it must be a constant multiple of $\Phi_p$. Evaluation at $1$ makes the constant $1$. Each column therefore has exactly one cell. All edges in the connected tile are horizontal, so $T$ is a horizontal bar. The same argument applies to $H$.

For a nonbar, $F,H$ must thus be coprime. Subtracting the projection equations gives $F\mid H(U_y-V_x)$, hence $F\mid U_y-V_x$. Evaluating at $1$, since $F(1)=p$, yields $p\mid a-b$. But $a+b=p$ is odd, so $a-b=\pm p$. Only one axis-swap class occurs.

Apply one common square symmetry if necessary so that every placement preserves the axes. There are four such signed-coordinate orientations. Central symmetry identifies orientations differing by the half-turn, leaving at most two effective types. Those two differ by a single fixed reflection, so Jandhyala's fixed-reflection theorem [2, Theorem 2] gives a bar, the desired contradiction.
$\square$
**More general marginal criterion.** 
The projection argument above needs only individually reflection-symmetric coordinate marginals, up to translation. Their symmetry centers are integral, since the sum of their integer coefficients is odd. Recenter the profiles independently, absorbing shifts into the placement monomials. For a nonbar tile with these symmetric marginals, every placement must preserve the axes after one common symmetry. If the tile also has an axis-parallel reflection symmetry, the four possible sign orientations yield at most two effective types; these differ by a fixed reflection or half-turn and are excluded by [2]. A second criterion uses diagonal projections.

## Monotone path tiles

**Theorem.** 
Let $p$ be prime. If the cells of $\{0,\ldots,p-1\}^2$ are partitioned into translates of $D_4$-images of a single $p$-cell monotone path tile, then the tile is a straight bar.


Write $u=x+y$ and $v=x-y$. A monotone path in the positive $x,y$ directions has one point in each of $n$ consecutive $u$-levels. In increasing $u$-order its $v$-increments form a word with letters in $\{-1,1\}$.

**Lemma.** 
For odd prime $p$, if a nonbar monotone path tile tiles the $p\times p$ square, all copies can be read as positive $x,y$-step paths after applying one common square symmetry.

**Proof.** 
Normalize the prototile to positive steps, and reduce $u,v$ modulo $p$. Its $u$-projection is uniform on $\mathbb F_p$. Its $v$-projection is not uniform: both types of step occur, so a change of sign in the $v$-increments causes a repeated value. Adjacent values differ, so the projection is not concentrated at one residue.

There is a least $k\in\{1,\ldots,p-2\}$ for which the $k$-th power sum $M$ of the $v$-projection is nonzero in $\mathbb F_p$. Indeed, let $c_j$ denote the multiplicity of residue $j$. The matrix with rows $(j^r)_{j\in\mathbb F_p}$, $0\le r\le p-2$, has rank $p-1$, by the root bound for polynomials. Its nullspace consists of constant vectors, since the uniform power sums of these degrees are zero (including degree zero). If all the power sums vanished, the $c_j$ would be equal modulo $p$. Each is less than $p$ and their total is $p$; they would all be $1$, a contradiction.

A lattice symmetry permutes $u,v$ and changes their signs; translation adds constants. By binomial expansion the first nonzero power sum $M$ of the nonuniform projection becomes $\epsilon^k M$ when that projection is signed by $\epsilon\in\{-1,1\}$ and translated. The uniform projection contributes zero. Both board projections have zero $k$-th power sum, since each residue occurs $p$ times. Dividing each board equation by $M$, if $k$ is even then the number of tiles putting the nonuniform projection on either axis is divisible by $p$; thus all put it on the same axis. If $k$ is odd, on each axis the positive and negative counts are congruent modulo $p$. If all four counts were less than $p$, they would be equal in pairs as integers, making their total even. Hence one count is $p$, again forcing a common axis. A board symmetry arranges that the uniform axis is $u$; reading in increasing $u$ then gives positive $x,y$-steps for every copy.
$\square$

**Lemma.** 
In an odd $n\times n$ square tiled by congruent $n$-cell paths all admitting positive $x,y$-steps, each tile is a bar.

**Proof.** 
We may assume $n>1$. Tile starts have $u$-levels in $\{0,\ldots,n-1\}$. No path has left before the central diagonal, and the diagonal sizes on the expanding half are $1,2,\ldots,n$; consequently there is precisely one start at each level $s$. Denote the tile by $s$, and its step word by $e_s(1),\ldots,e_s(n-1)$. It occupies levels $s$ through $s+n-1$. Two tiles cannot reverse their strict $v$-order while both are present: their $v$-difference is even and can change by at most $2$ per step, so reversing order would require a collision.

Fix $s<t$ and put $d=t-s$. During the transition from level $t-1$ to $t$, an old slot indexed $i$ moves to new slot $i$ with step $-1$ or to slot $i+1$ with step $+1$, with slots indexed by increasing $v$. An adjacent $+1,-1$ pair would collide. Thus the old slots move by a block of minus steps followed by a block of plus steps; the new tile $t$ fills the slot between these blocks. In particular $e_s(d)$ is negative precisely if tile $s$ is to the left of tile $t$ in $v$-order. On contracting from level $s+n-1$ to $s+n$, tile $s$ alone departs. Survivors to its left move by $+1$, and those to its right by $-1$: order preservation fixes each survivor's new slot index, while the smallest $v$-value increases by $1$. The step of tile $t$ at this transition is $e_t(n-d)$. Comparing the two transitions gives
$
e_s(d)=e_t(n-d).\tag{1}
$

Fix a reference word $w$. The four axis-preserving choices give
$
w,\quad -w,\quad \operatorname{rev}(w),\quad -\operatorname{rev}(w).
$
They independently change the signs of the two diagonal coordinates; we always read in increasing $u$. Set $r_j=w_jw_{n-j}=r_{n-j}$, and write $e_s(j)=\sigma_s w_jr_j^{\rho_s}$ with $\sigma_s\in\{-1,1\}$ and $\rho_s\in\{0,1\}$. Equation (1) gives
$
\sigma_s\sigma_t=r_d^{\,1+\rho_s+\rho_t}.
$
If $r_d=-1$ for some $d$, the signs $\tau_s=\sigma_s(-1)^{\rho_s}$ must be opposite for every pair with index distance $d$ or $n-d$. Following the step $d$ in $\mathbb Z/n\mathbb Z$ then alternates signs around a cycle of odd length $n/\gcd(n,d)$, impossible. Thus $w$ is palindromic, and the same equation forces all $\sigma_s$ equal. The words are now identical. The sign of their first letter orders every pair of consecutive starts in the same direction on the common central diagonal. By transitivity every pair of starts is ordered in that direction. The entry rule therefore makes every letter equal to the first. Such a word gives a bar.
$\square$

For $p=2$ a monotone path tile is a domino. For odd $p$, a nonbar would have to be aligned by the first lemma, contradicting the second. This proves the theorem. The argument does not address path shapes with steps that cannot be made positive by a single lattice symmetry, or general connected polyominoes.


## All nontrivially symmetric tiles
**Theorem.** 
Let $p$ be prime and let $T$ be a connected $p$-cell polyomino. If $T$ has any nonidentity symmetry from $D_4$ up to translation and $p$ congruent copies of $T$ tile the $p\times p$ square, then $T$ is a bar.

**Proof.** 
Again $p=2$ is immediate. For odd $p$, first suppose the two coordinate profiles of the tile coincide up to translation or reversal. Choose a sign convention on the source coordinates so both agree, up to a monomial, with a polynomial $F$. For either projection of the tiled board there is an equation
$
F U+F^*V=B,\qquad F^*(t)=F(t^{-1}),
$
where $B=p t^{-m}\Phi_p(t)$ is symmetric, and $U(1)+V(1)=p$. All monomial factors introduced by recentering each profile are absorbed into $U,V$. If $F,F^*$ have a common irreducible factor, that factor must divide $p\Phi_p$; by the argument in the central-symmetry section, $T$ is a bar. In particular, if $F,F^*$ are associated, the nonunit $F$, whose value at $1$ is $p$, must have such a factor. Otherwise $F,F^*$ are coprime. Reflecting the equation gives $F^*U^*+FV^*=B$, so
$
F\mid F^*(V-U^*),\qquad F\mid V-U^*.
$
Evaluation at $1$ yields $p\mid V(1)-U(1)$. Since $p$ is odd and their sum is $p$, one of the counts is zero. Every placement therefore chooses the same sign of the common profile on this output axis.

Repeat independently on the other output axis. The two output signs are now fixed. In the signed-permutation representation of $D_4$, there are at most two possible orientations, one preserving the source axes and one swapping them. Their products of coordinate signs are identical (any fixed sign changes used to align the two source profiles cancel in the comparison). Their permutation signs are opposite, so their determinants are opposite. Their relative transformation is a fixed reflection, and [2, Theorem 2] rules out a nonbar. In particular, any tile with a diagonal reflection symmetry has matching coordinate profiles up to translation or reversal and is covered by this argument.

Next, suppose instead the two diagonal profiles in $u=x+y$, $v=x-y$ coincide up to translation or reversal. The same one-variable equations apply, since $D_4$ acts by signed permutations on $u,v$, but the board marginal is $B=t^{-(p-1)}\Phi_p(t)^2$. A common irreducible factor of $F,F^*$ must be $\Phi_p$. If this occurs, evaluation at a primitive $p$th root and collecting exponents by residue gives a polynomial of degree at most $p-1$ divisible by $\Phi_p$. Its coefficient sum is $p$, so every diagonal residue occurs once. A simple path within a connected $p$-cell tile has at most $p-1$ edges, and each edge changes the diagonal coordinate by one in absolute value. Consequently its diagonal span is at most $p-1$, and it has one cell at each of $p$ consecutive levels. Connectivity forces a monotone lattice path; the preceding monotone-path theorem gives a bar. In the coprime case, the reflection subtraction on each diagonal axis fixes its output sign as before, again leaving two relative orientations differing by a fixed reflection in $D_4$. These are excluded by [2, Theorem 2]. Any tile with an axis-parallel reflection symmetry has matching diagonal profiles up to translation or reversal, since such a reflection interchanges $u,v$ up to signs.

Finally, a tile with a nontrivial rotational symmetry is centrally symmetric (a quarter-turn squares to a half-turn), which is the first theorem. The remaining nonidentity symmetries in $D_4$ are all reflections, just handled. This exhausts the possibilities.
$\square$

Thus any counterexample to the unrestricted prime-square tiling conjecture must be a completely asymmetric tile (no nonidentity $D_4$ symmetry up to translation), not a monotone path, and with neither pair of coordinate or diagonal profiles matching up to a translation or reversal. The unrestricted problem remains open.

## Verification status
The integer-polynomial marginal dichotomies, board profile identities, orientation reductions, and geometric profile lemmas have been checked in Lean 4.19.0 with Mathlib (standard axioms only). In particular the formal proof connects uniform coordinate profiles to horizontal bars and uniform diagonal profiles to ordered monotone paths. The accompanying extended geometry file also verifies signed coordinate normalization and ordinary-coordinate alignment from finite placed-cell cover data. Deriving all geometric hypotheses from an arbitrary tiling, the diagonal/reflection cases, and the full classification remain written proofs; this is not a claim of end-to-end formalization.

**Disclosure.**  AI tools assisted with proof development, verification, and preparation. This is a research snapshot for review, with no priority claim.

## References

[1] [MathOverflow question 487157](https://mathoverflow.net/questions/487157).

[2] V. Jandhyala, [*Prime squares and half-turns*](https://vamshij.com/research/prime-squares-half-turns/), preprint v1, 10 October 2026, Theorems 1–2.

The unrestricted problem is tracked as [Left to Solve mo-487157](https://lefttosolve.com/p/mo-487157).