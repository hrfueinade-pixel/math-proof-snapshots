# Verified obstructions to congruent polyomino tilings of squares

Three families of non-tiling results related to [MathOverflow question 487157](https://mathoverflow.net/questions/487157), about tiling a prime-order square with congruent connected lattice tiles. Each statement below has a complete Lean 4.19.0 proof of the stated scope, using the actual finite square, an exact list partition, and all eight square symmetries (rotations or reflections) together with integral translations.

These are scoped contributions, **not a solution of the unrestricted conjecture**. The statements are stronger than prime-only statements where indicated, but do not address all tile shapes. AI assistance was used in developing and checking the proofs. No claim of priority or peer review is made.

| Result | Precise scope | Lean theorem |
| --- | --- | --- |
| [Four singleton parity projections](singleton/README.md) | For odd n > 1, if each family of lines x, y, x+y, x−y has exactly one line containing an odd number of prototype cells, there is no exact tiling by n congruent copies. No primality or connectedness assumption. | `ParityCenter.no_split_d4_tiling` |
| [Long-width obstruction](long-width/README.md) | For positive integer d, odd n > 2d²+6d, and a connected n-cell polyomino of width n−d, no exact n×n square tiling by n congruent copies exists. In particular, width n−2 is excluded for all odd n > 20. | `RowParity.no_d4_long_polyomino` |
| Finite width n−2 cases: [n=5](n5/README.md), [n=7](n7/README.md), [n=9](n9/README.md) | Every connected n-cell polyomino of width n−2 is excluded in the corresponding n×n square. | `RowParity.no_width_three_five`; `RowParity.no_width_five_seven`; `GeneratedMask.no_width_7_9` |

Here width means the number of columns in the normalized bounding box, i.e. max x − min x + 1. For the long-width and finite cases, all n prototype cells are distinct and connected by edges; normalization merely translates the horizontal coordinates. No bound on height is assumed. Cases n=11,13,15,17,19 are not included as Lean-verified results in this snapshot.

## Verification

The included sources use Lean 4.19.0's core/Std library, without Mathlib. All three result families use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` as applicable). No `sorry`, `admit`, `native_decide` or additional mathematical axioms are used. Finite certificates contain explicit shape enumerations, coverage and negative-search checks verified by ordinary kernel reduction, and checked bridges from the certificates to actual arbitrary-prototype tilings.

From this directory, with pinned Lean 4.19.0 on PATH:

```sh
sh verify.sh singleton
sh verify.sh long-width
sh verify.sh n5
sh verify.sh n7
sh verify.sh n9
```

Or run `sh verify.sh all`. Allow several minutes for the larger exact finite certificates, especially n=9. The wrapper copies the sources into an isolated temporary directory so that every run is source-only, with no reliance on existing compiled objects. Identical modules shared by the width proofs are stored once in `common/`; per-package manifests identify the shared modules included in each replay. The n=9 source checksums are also validated. Prior successful source-only verification records are included in the subdirectories. 
