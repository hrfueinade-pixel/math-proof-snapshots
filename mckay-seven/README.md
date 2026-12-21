# Exact seven-vertex quartic-moment extremizer

The exact optimum for $(v,k)=(7,3)$, and the two-class form of all optimizers, are proved in [paper.md](paper.md). This is only a special case of the general conjecture. AI-assisted research; no claim of priority.

Run `node verify.js` to reproduce the exact integer projector identities and derivative checks. The real-optimization argument is written. The supplementary Lean files verify finite projector identities and real-arithmetic ingredients, not the complete optimization theorem. The included logs document earlier pinned builds in Lean 4.19.0 with Mathlib v4.19.0. To recheck:

```sh
lake update
lake exe cache get
lake env lean McKay7Finite.lean
lake env lean McKay7Arithmetic.lean
```
