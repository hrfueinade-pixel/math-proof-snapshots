# Exact finite cases of the Berger–Mani sum-intersection conjecture

Research draft, not a peer-reviewed publication.

- [Readable manuscript](paper.md) and [LaTeX manuscript](paper.tex)
- Exact maxima: 4096 (14 elements), 8192 (15), and 16384 (16)
- All three complete finite-family theorems checked in Lean 4.19.0 with finite `native_decide` certificates
- Independent integer certificate verifier: `python3 verify.py`; optional slower cross-check: `python3 verify.py --direct`
- Run separately: `lean SumIntersecting14.lean`, `lean SumIntersecting15.lean`, `lean SumIntersecting16.lean`. Lean 4.19.0 is pinned in `lean-toolchain`; the n=16 file may take several minutes.

No external review or priority claim. The results here do not settle the general conjecture; consult the latest literature for its current status. AI assistance is disclosed in the manuscript.
