# Lean verification of 55 fixed-shore pooled-testing table entries

This AI-assisted formalization certifies **55 of the 72** finite-base exact maxima published by Fedor Karpelevitch in [*Quantitative group testing with a fixed shore: sharp asymptotics and exact formulas*](https://arxiv.org/abs/2611.09076v2). It does not claim new numerical records or priority.

For two disjoint groups of sizes n and m, exactly one hidden item belongs to each group. A permitted adaptive test selects elements from either group and returns the number of hidden items selected (0, 1, or 2). Write `sbWin n m d` for the existence of a strategy identifying both items in at most d tests. In Lean, zero-sized shores represent vacuous candidate sets. Each verified entry U(d,m) below is a theorem of the form

```lean
∀ n, sbWin n m d ↔ n ≤ U
```

This means the stated maximum is achievable and one more item is impossible; monotonicity proves the threshold for every n.

| Tests d | m=1 | m=2 | m=3 | m=4 | m=5 | m=6 | m=7 | m=8 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 4 | 3 | 2 | 1 | 0 | 0 | 0 | 0 |
| 3 | 8 | 7 | 5 | 4 | 3 | 2 | 2 | 1 |
| 4 | 16 | 15 | 12 | 10 | 9 | 7 | 6 | 5 |
| 5 | 32 | 31 | 27 | 24 | 22 | 19 | 17 | 15 |
| 6 | 64 | 63 | 58 | 54 | 50 | 46 | 42 | — |
| 7 | — | — | — | — | — | — | — | — |
| 8 | — | — | — | — | — | — | — | — |

A dash means the exact maximum is **not certified in this package**, not that its published value is unknown. In particular, `QGTLevel6Roots.exact_6_7` proves `∀ n, sbWin n 7 6 ↔ n ≤ 42`. The nine-test, nine-item-shore exclusion of 433 remains [computer-assisted](../README.md); this package does not establish that upper bound in Lean.

## Reproduce

Requirements: Python 3.10+ and the final Lean 4.19.0 toolchain (standard distribution, no Mathlib).

From this directory:

```sh
python3 replay.py --verify-only
python3 replay.py depth6-shore7
python3 replay.py all
```

Set `LEAN=/path/to/lean` if necessary. A full source replay can take significantly longer than ten minutes. Each case is isolated and compiled serially to limit memory. The script imports the exact root statements after compilation and checks their axiom reports against `propext`, `Classical.choice`, and `Quot.sound`. The packaged sources and theorem roots previously passed Lean 4.19.0 verification in staged builds; this distribution has been checked for byte integrity and dependency closure, not rerun in its entirety after repackaging.

To inspect the original-named source modules without building:

```sh
python3 replay.py all --extract extracted
```

The [manifest](manifest.json) lists dependency order, SHA-256 digests, and each exact statement endpoint. [lean-sources.zip](lean-sources.zip) stores each distinct unmodified Lean source body once. Cases with an identically named but different module use separate extraction directories. No compiled Lean artifacts, native decision certificates, or external data downloads are required for replay.

## Verification method and attribution

Positive strategies use indexed rectangular count branches and sound embeddings into the full candidate-pair state. Negative certificates cover every count allocation, using checked area, star and dominance terminal bounds, and prefix-tree rejection. The last depth-six stage splits large first-cut claims into separately checkable submodules. All numerical values and underlying finite-base witness/certificate data are credited to Karpelevitch, [supplementary evidence DOI 10.5281/zenodo.23996093](https://doi.org/10.5281/zenodo.23996093), archive SHA-256 `e1c23271d3a07fb4879b403910f473799ddeb9e966ec877cc277abf810e5a347`. The Lean proof terms adapt the published data and checked recurrences; the source evidence archive itself is not copied into this package.

The supplementary evidence's license map assigns its evidence/data and documentation CC BY 4.0 and its checking code MIT. Original attribution and license notices are preserved in [source-licenses/CC-BY-4.0.license](source-licenses/CC-BY-4.0.license) and [source-licenses/MIT.license](source-licenses/MIT.license); this notice does not assign a new license to the rest of the repository. Source-derived data are adapted from the cited evidence under its terms. No endorsement or external peer review is implied.
