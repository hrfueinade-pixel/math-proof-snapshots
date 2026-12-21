# Width-seven tiles in the 9×9 square

The theorem `GeneratedMask.no_width_7_9` excludes every connected nine-cell lattice
prototype of normalized horizontal width seven, for all eight D4 orientations
and arbitrary integral translations. It has no assumed vertical height
constraint and excludes every exact partition of the actual board.

The general checked reduction `RowParity.no_width_two_shift_orbit` proves
non-tiling from finite checked shape enumeration, orbit witnesses and rejection trees.
Bit masks are proved to represent exact sets and disjoint removal; the no-cover
tree verifier is sound. All fitting D4 placements are covered by base-mask shifts,
and certificate representatives are related by explicit checked placements.

The proof checks 275 normalized shapes, 77 reflection-orbit representatives and
712 rejection-tree nodes. `Stage1`–`Stage7` compute the width/surplus dynamic
program; `Filter9_*` validate the zero-y and reachability filters, and
`StagedShape9` combines them. `Mask9Chunk*` verifies each representative's
bit-mask rejection tree. `Mask9Join` combines the orbit coverage and proves
the arbitrary-prototype theorem. `FinalCheck9.lean` imports the full theorem
and prints its statement and axiom dependencies.

All sources passed Lean 4.19.0 compilation on December 21, 2026; the final
import is recorded in `final9.log`. The proof uses only standard axioms,
without sorry/admit/native_decide. Reproduce by running `sh verify.sh n9`
from the parent directory; this verifies source hashes and compiles each
module from scratch. This is one finite width class, not the unrestricted conjecture.
