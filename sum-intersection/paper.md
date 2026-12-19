# Exact finite cases of the Berger–Mani sum-intersection conjecture

**Anonymous research draft, December 2026.** This manuscript and its verification materials are posted for review. No claim of priority is made. The general conjecture remains unresolved.

## Abstract

We establish the conjectured optimum for sum-intersecting families on 14, 15 and 16 elements: 4,096, 8,192 and 16,384, respectively. The upper bounds follow from nonnegative integer certificates for the Fourier linear programming bound of Berger and Mani. All three cases are additionally formalized end to end in Lean 4.19.0. The exact verification is independent of the numerical optimization used to discover the certificates.

## 1. Setting and main theorem

Write $[n]=\{1,\ldots,n\}$. A subset is sum-free if it contains no $a,b,a+b$ (the summands may be equal). A family $\mathcal F\subseteq\mathcal P([n])$ is sum-intersecting if the intersection of any two members contains such a sum. Let $M(n)$ be its maximum possible size. Berger and Mani [1] conjectured $M(n)=2^{n-2}$ for $n\ge2$ and showed a universal upper bound $0.32\cdot2^n$.

**Theorem.** $M(14)=4096$, $M(15)=8192$, and $M(16)=16384$.

The family of all subsets containing both 1 and 2 shows $M(n)\ge 2^{n-2}$, since $1+1=2$. We prove the matching upper bounds for these three dimensions. The underlying Fourier method is a special case of [1, Proposition 2.3]; the contribution of this draft is the explicit finite certificates and their formal verification.

## 2. Integer certificate lemma

Identify subsets with the Boolean cube $G=\mathbb F_2^n$ and put $N=2^n$. Addition means symmetric difference. Call a shift $d$ admissible if the complement of its support is sum-free. If $f$ is the indicator of a sum-intersecting family, then $f(x)f(x+d)=0$ for every admissible $d$ and every $x$. Indeed, the intersection of $x$ and $x+d$ lies in the complement of $d$.

**Lemma (integer Fourier certificate).** Let $w_d$ be nonnegative integers supported on admissible shifts, with $W=\sum_d w_d>0$. Define

$$
\lambda_s=\sum_{d} w_d(-1)^{s\cdot d}.
$$

If $\lambda_s\ge -K$ for all $s\ne0$, where $K\ge0$, then

$$
M(n)\le\left\lfloor\frac{NK}{W+K}\right\rfloor.
$$

**Proof.** Write $m=\sum_x f(x)$ and let $F(s)=\sum_x f(x)(-1)^{s\cdot x}$ be the unnormalized Walsh transform. Parseval gives $\sum_s F(s)^2=Nm$ and $F(0)=m$. Translation multiplies each Walsh coefficient by the corresponding character. Therefore, by bilinear Parseval,

$$
\sum_s\lambda_s F(s)^2=N\sum_{x,d} w_d f(x)f(x+d)=0.
$$

The term at $s=0$ is $Wm^2$, while the remaining terms sum to at least $-K(Nm-m^2)$. Rearranging gives $(W+K)m\le NK$ when $m>0$; the empty family is immediate. Taking the integer floor finishes the argument.

## 3. Exact certificates

Bit $i-1$ represents element $i$. Each included weight file contains pairs of the form `mask:weight`; omitted weights are zero.

| $n$ | Positive shifts | $W$ | $K=-\min_s\lambda_s$ | Certified bound |
|---:|---:|---:|---:|---:|
| 14 | 108 | 3,000,004 | 1,000,008 | 4,096 |
| 15 | 1,400 | 10,000,000,003 | 3,333,333,349 | 8,192 |
| 16 | 1,954 | 9,999,999,998 | 3,333,333,360 | 16,384 |

Every shift was checked against every Schur triple in its dimension, including the repeated-summand triples. The values of $K$ are obtained by exact Walsh sums. Substitution into the lemma proves the upper bounds in the table. The family containing 1 and 2 attains each, completing the theorem.

The integer floor is essential. The rounded weights are not claimed to achieve the stronger real-valued inequality $K\le W/3$.

## 4. Search and reproduction

For normalized weights, the target is to maximize the minimum Walsh value toward $-1/3$. For any $i$ with $2i\le n$, the admissible shift must contain $i$ or $2i$, so its character values on these two singleton masks and their union sum to $-1$. At an exact ratio of $1/3$, these three spectral values must all equal $-1/3$. In dimension 16 there are twenty distinct such forced rows.

The certificates were found using linear programming and iterative generation of violated Walsh constraints, then rounded to sufficiently precise integer weights. The proof does not rely on floating-point numerical optimization, optimality of the search, or any solver.

Run `python3 verify.py` to check the weights, admissibility and all Walsh values using integer arithmetic. A slower direct signed-sum cross-check is available using `python3 verify.py --direct`. The exact values checked are those in the table.

## 5. Formal verification

The self-contained Lean files establish the upper and lower bounds for arbitrary Boolean family indicators on the respective cubes, with the actual sum-intersection predicate. They prove the general bilinear Walsh Parseval and translation identities, derive the weighted-energy bound, verify the concrete weights and their spectrum, and certify the attaining family. All three complete results passed Lean 4.19.0. The exact theorem declarations are `Actual14.exactMaximum`, `Actual15.exactMaximum`, and `Actual16.exactMaximum`.

Concrete numerical checks use Lean's `native_decide`, whose trust includes compiled evaluation (`Lean.ofReduceBool`). The structural proof uses Lean theorem checking. The reported axiom dependencies are `propext`, `Quot.sound`, `Lean.ofReduceBool`; there are no placeholders or custom mathematical axioms. Build each Lean file separately with the pinned version.

## 6. Scope and disclosure

These are three finite cases, not a solution of the full conjecture. A structural construction or obstruction for normalized admissible-shift certificates in arbitrary dimension is a possible next step.

AI systems assisted in theorem exploration, code, computational certificate discovery, formalization and manuscript preparation. This is a draft posted for review, not a peer-reviewed publication. Author information is deliberately omitted.

## Reference

[1] A. Berger and N. Mani, *On sum-intersecting families of positive integers*, arXiv:2304.14167 (2023), Proposition 2.3. https://arxiv.org/abs/2304.14167
