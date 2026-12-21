# Exact two-fold toroidal line covers for every multiple of three

For every positive multiple $k$ of three, the least number of marks on the $k$ by $k$ torus with at least two marks in each row, column, and wrapped diagonal of either slope is **$2k+2$**. Thus
$$D(k,(\mathbb Z/k\mathbb Z)^2)=1-\frac{2}{k}-\frac{2}{k^2}.$$

Marks denote the *complement* of occupied cells in [Ku, Monochromatic k in a row, §5.1.1](https://arxiv.org/pdf/2606.12880v1#page=20). Maximum cardinality implies saturation. The lower bound is proved in the companion toroidal-ku argument (Lean theorem `Ku.lower`). Here is a matching construction.

## Construction

Write $k=3m$. For $m=1$ mark every cell except the origin. For $m\ge2$ use representatives $0\le x<k$, and reduce all second coordinates modulo $k$. Put two marks at each $x$:
$$
 y\in\begin{cases}
 \{2x-1,2x+2\},&0\le x<m,\\
 \{2x,2x+1\},&m\le x<3m.
 \end{cases}
$$
Add $(k-1,0)$ and $(m,2m-1)$. No row has coinciding base marks, since $k\ge6$. The two extra marks use different rows and are not among their base pairs: those are $k-2,k-1$ and $2m,2m+1$, respectively.

## Proof

Each $x$ occurs at least twice. For the other three directions compare with the baseline $y=2x,2x+1$ on **all** rows, before changing the initial block and adding the two extra marks.

* **Columns $y$.** The baseline lists $0,1,\ldots,2k-1$ before reduction, so each residue occurs twice. In the initial block the list $0,\ldots,2m-1$ becomes $-1,2,1,4,3,6,\ldots,2m-3,2m$. In multiset terms this removes $0,2m-1$ and inserts $-1,2m$. The extras restore both removals.
* **Diagonals $y-x$.** The baseline lists $x,x+1$, hence every residue twice. In the initial block the two inclusive intervals $[0,m-1]$ and $[1,m]$ become $[-1,m-2]$ and $[2,m+1]$. Thus $m-1,1$ are removed and $-1,m+1$ inserted. The extras restore $1,m-1$, including the double removal when $m=2$.
* **Diagonals $x+y$.** The baseline lists $3x,3x+1$. Each residue congruent to zero or one modulo three occurs three times, once in each block of $m$ consecutive rows. After the change, the last two blocks still supply those residues twice. In the first block both $3x-1$ and $3x+2$ individually traverse the entire residue class two modulo three exactly once. So all residues occur twice even before the extras.

This refutes Conjecture 5.4 for **every** positive multiple of three. It does not settle Conjecture 5.2. That comparison now asks precisely whether the infinite grid has strictly greater occupied density than $1-2/k-2/k^2$. The paper's lower bound $1-2/(k-1)$ is smaller by $2/(k^2(k-1))$, so it cannot establish the comparison on its own.

The proof above is elementary and uniform. The supplied Python check illustrates the construction but is not a substitute for the proof. The Lean statement `KuUniform.uniform_minimum` includes both bounds for every positive multiple of three. The proof also checks that the construction has no duplicate marks. It was checked with the Lean 4.19 source bootstrap using only `propext`, `Classical.choice`, and `Quot.sound`; a clean replay with final Lean 4.19.0 now also passes. Run `sh verify.sh` in this directory. No priority claim is made.


Research snapshot; AI-assisted work. No claim of priority or peer review.
