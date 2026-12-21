# n=7 width-five finite exclusion: fully checked
The final theorem RowParity.no_width_five_seven states that a connected list
of seven distinct integer lattice cells of normalized horizontal width five
(x-extrema 0 and 4) cannot tile a 7-by-7 square with seven congruent copies,
using arbitrary translations, rotations and reflections (FullPlacement).
No height constraint is assumed. The exact board partition is represented
by List.Perm. FiniteNormalize derives short-axis height at most three
and translates the prototype to the first three rows.

AdjShapes covers every normalized candidate. Orbit7Join verifies the
explicit enumeration of 121 shapes and all permutation/isometry witnesses
to 36 representatives. All representative searches are kernel-verified
using ordinary decide. The general search_complete theorem shows that an
actual tiling would produce a successful exact-cover search.
Actual7 proves the stated arbitrary-prototype impossibility theorem.

From the parent directory, reproduce via `sh verify.sh n7` on Lean 4.19.0. Fresh
source-only replay of all 27 modules completed December 21, 2026; final
axioms [propext, Classical.choice, Quot.sound]. AuditAll.lean independently
prints the 36 certificate axioms (all [propext]). No sorry/admit/native_decide.
This proves this specific width class, not the general prime-square conjecture.
