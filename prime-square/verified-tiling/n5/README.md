# Width-three pentomino exclusion in the 5×5 square

Lean 4.19.0, source-only. From the parent directory, replay with `sh verify.sh n5`.
`RowParity.no_width_three_five` excludes every connected five-cell lattice prototype
of normalized width exactly three, for all translations and eight D4 orientations
and actual exact-cover list partition. No connectedness/geometry assumption beyond
four-neighbor connectedness, no assumed y bounds or partial certificate.
`FiniteCover.search_complete` proves a real tiling must cause the bounded search to
return true; `RowParity.candidate_mem` proves exhaustive D4 placement coverage;
`FiniteSmall.all5_false` verifies all 31 normalized connected shapes via kernel
reduction using decide, no native_decide. `shapes5_eq` verifies exact shape enumeration.
`FiniteNormalize`, `FiniteShapes`, `ConnectedCuts`, and `Actual5` bridge arbitrary
input prototypes to the finite checker. Standard axioms only.
This is one finite width class, not the whole prime-square tiling conjecture.
`Reflect` independently verifies D4+translation composition and transport of copies.
