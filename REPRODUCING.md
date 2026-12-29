# Reproducing the mathematical results

Start with the [research index](README.md). Follow the linked contribution README for its theorem, exact scope, source, and trust boundary. Commands below assume a fresh checkout of the commit being reviewed.

## Requirements

- Python 3.10 or later (standard library only for the quick checks).
- Node.js 18 or later (for the exact JavaScript verifiers).
- Lean 4.19.0, installed through elan or an equivalent pinned toolchain, for the existing repository-wide replay. The global prime-square topology snapshot separately uses Lean 4.33.1 and its pinned Mathlib commit.
- A POSIX shell and Bash for the existing Lean replay scripts.
- A C++17 compiler (g++) for the full pooled-testing recomputations. NumPy is required for the standalone ten-item-shore upper replay.
- Network access and Mathlib v4.19.0 for the two Mathlib-based contributions. Their Lake configuration pins the Mathlib version; a fresh `lake update` downloads dependencies. They are not claimed to be hermetic/offline builds.

## Repository checks

```sh
sh verify.sh docs
sh verify.sh quick
sh verify.sh lean
```

- **docs** checks the index and relative file links in the root and contribution README files. It does not check mathematical statements.
- **quick** adds the small independent computational checks. In pooled testing, it checks the winning strategy and saved upper-bound verdicts, but **does not independently recompute the exclusions of 433**.
- **lean** runs the standalone Lean proof replays, including the finite certificates that use native computation. It does not run Mathlib-dependent proofs, the full C++ pooled-testing search, or the new large finite tiling and fixed-shore table proofs. These have separate instructions below.

All three modes fail if a required command fails. The Lean mode can take several minutes or longer; it requires Lean 4.19.0 on PATH. The quick checks use Python assertions; do not disable them.

## Individual verification commands

Run these commands from the repository root, in separate shells or as written with subshells:

| Contribution | Reproduction command |
| --- | --- |
| [Sum-intersection, finite maxima](sum-intersection/README.md) | `(cd sum-intersection && python3 verify.py && lean SumIntersecting14.lean && lean SumIntersecting15.lean && lean SumIntersecting16.lean)` |
| [Sum-intersection, anchor restrictions](sum-intersection/structural-anchors/README.md) | `(cd sum-intersection/structural-anchors && node five-anchor-check.js && node three-intersection-check.js)` |
| [Prime-square tilings](prime-square/README.md) | Follow the pinned Mathlib setup and four Lean commands in the linked README. |
| [Verified tiling families](prime-square/verified-tiling/README.md) | `(cd prime-square/verified-tiling && sh verify.sh all)`; select singleton, long-width, n5, n7, n9, or endpoint for one isolated replay. |
| [Global prime-square topology and phase duals](prime-square/global-topology/README.md) | Follow the independent Lean 4.33.1 / pinned Mathlib replay in the linked README. |
| [Infinite endpoint tiling obstructions](prime-square/verified-tiling/endpoint/README.md) | `sh prime-square/verified-tiling/verify.sh endpoint`; `(cd prime-square/verified-tiling/endpoint && python3 verify.py)` |
| [QGT construction](qgt-nine-tests-432/lean/README.md) | `(cd qgt-nine-tests-432/lean && sh verify.sh)` |
| [QGT upper-bound ingredients](qgt-nine-tests-432/upper-lean/CAPACITY.md) | `(cd qgt-nine-tests-432/upper-lean && bash verify-capacity.sh)` |
| [QGT upper-bound full recomputation](qgt-nine-tests-432/proof/README.md) | `(cd qgt-nine-tests-432 && python3 proof/replay.py --full)` |
| [QGT exact ten-item shore](qgt-nine-tests-ten-shore-419/README.md) | `(cd qgt-nine-tests-ten-shore-419/lean && sh verify.sh)` for Lean; `(cd qgt-nine-tests-ten-shore-419 && sh verify-upper.sh)` for full exact upper replay (about 12 minutes on eight workers; NumPy required). |
| [QGT exact eleven-item shore](qgt-nine-tests-eleven-shore-406/README.md) | `sh qgt-nine-tests-eleven-shore-406/verify-lower.sh` for two constructions; `sh qgt-nine-tests-eleven-shore-406/verify-upper.sh` for a fresh upper replay (five workers, depends on the previously checked 419 data). |
| [QGT fixed-shore base table](qgt-nine-tests-432/table-verification/README.md) | `(cd qgt-nine-tests-432/table-verification && python3 replay.py --verify-only)` checks source packaging; replace --verify-only with all for full Lean replay (potentially much longer than ten minutes). |
| [Alternating-gap rakes](alternating-gap-rakes/README.md) | `(cd alternating-gap-rakes && sh verify.sh)` |
| [i-Mark, subtract 1](imark-universal/README.md) | `(cd imark-universal && sh verify.sh)` |
| [i-Mark, coprime stride](imark-coprime-stride/README.md) | `(cd imark-coprime-stride && sh verify.sh)` |
| [i-Mark, subtract 2 / divide 2 or 3](imark-223/README.md) | `(cd imark-223 && sh verify.sh)` |
| [Toroidal line covers](toroidal-ku-uniform/README.md) | `(cd toroidal-ku-uniform && sh verify.sh)` |
| [McKay extremizers](mckay-seven/README.md) | `(cd mckay-seven && node verify.js)`; follow the linked Mathlib setup for supplementary Lean proofs. |
| [Mayhew–Royle asymptotic basis count](mayhew-royle-asymptotic/README.md) | `(cd mayhew-royle-asymptotic && node verify.js)` checks finite local identities only; the unbounded theorem is a written proof. |
| [Mayhew–Royle nested evaluation flags](mayhew-royle-asymptotic/nested-flags/README.md) | `(cd mayhew-royle-asymptotic/nested-flags && python3 verify.py)` checks the stated finite rational rank and integer interval examples. |

The standalone test of the three i-Mark modules uses their shared source layout in this repository. Keep the directory structure intact.

## Interpreting results

A green verification script confirms its advertised scope only. A saved log check is not an independent recomputation, a finite check is not a proof for unbounded parameters, and a checked Lean lemma does not formalize an entire written argument. The individual READMEs identify which trust boundary applies. When reporting a result, record the commit, command, tool versions, and exact theorem or certificate checked.

## Binary 8-deck snapshot (Lean 4.33.1)

Run `python3 binary-eight-deck-67/verify_known_pairs.py` to check the exhibited collisions only. The exact local proof has a separate pinned toolchain and modular replay plan in [REPLAY.md](binary-eight-deck-67/REPLAY.md); run `python3 binary-eight-deck-67/replay/reconstruct.py --verify-only` to check the included source/data bundle. The full theorem is not replayed by the repository-wide checks.
