# Fully geometric long-width exclusion, Lean 4.19.0

`RowParity.no_d4_long_width_full`: odd n, n>2d²+6d, connected n-cell nonflat prototype with longitudinal x extrema 0 and n-d-1 and all cells in that interval, n congruent D4 copies (all eight signed-coordinate permutations with translations), actual exact n×n square partition (List.Perm) is impossible. Connectedness is finite side-neighbor walks. No primality presumed. Source x-coordinate normalization is the only coordinate convention. The stronger theorem no_d4_long_polyomino derives nonflatness from distinct prototype cells and d>0. The named no_d4_width_minus_two_large specializes this to d=2, odd n>20. Short vertical spread, all-orientation confinement, central-column run, and parity contradiction are derived, not assumed.

Proof combines AxisForce counting with GridCrossing finite walk parity, WidthSpread connected-size bound, and LongWidth exact cover parity. All seven modules compile and terminal axiom audit only [propext, Classical.choice, Quot.sound]. No sorry/admit/native_decide or extra axiom. This covers width n−2 for all odd n≥21, and general n>2d²+6d; the included finite certificates separately cover n=5,7,9 for width n−2. It is not the unrestricted prime-square conjecture.

From the parent directory, run `sh verify.sh long-width`. AI-assisted proof, no novelty/priority claim.
