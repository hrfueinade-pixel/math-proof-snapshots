# Global boundary topology and phase-capacity duals

For a hypothetical nonbar tiling of a (p	imes p) square by (p) congruent connected (p)-cell polyominoes, we prove several necessary conditions. All eight square symmetries are allowed. The results concern [MathOverflow 487157](https://mathoverflow.net/questions/487157), and **do not settle the unrestricted conjecture**.

## Checked theorems

[PrimeGlobalTopologyCycle.lean](PrimeGlobalTopologyCycle.lean) contains complete proofs of the following statements for the stated actual finite board partitions:

- **Single simple boundary:** `GridCut.tiling_single_boundary_cycle` constructs an actual finite simple-graph cycle of lattice seam edges containing every edge separating a tile cell from its complement. The theorem uses connectivity of both the tile and its full-grid complement and excludes alternating diagonal-only occupancy of every (2	imes2) block. Primality is not required for this geometric implication.
- **Global separators:** `GridCut.contact_connected_after_delete` shows the tile-contact graph remains connected after deletion of any one tile. `GridCut.contact_connected_outside_small_union` extends this to a removed union fitting within a single-tile maximum span with room on a board face in each axis.
- **Parity and corner capacities:** `PrimeArbitraryPhase.prototype_dual` gives an exact shape-level four-phase dual inequality for odd (p), with corner capacity computed only from occupied prototype corners. The integer checkerboard and axial totals are derived from the actual cover. See [an infinite shape family](phase-family.md) illustrating the extra exclusion from this inequality; its family audit is written, rather than formalized in Lean.
- **Weighted wall dual:** `PrimeGeneralBoundaryDual.boundary_dual` sums arbitrary integer side weights, cell potentials, and corner charges. It supports exact residue-class or placement-level linear certificates without trusting their search algorithm.
- **Vertex curvature:** `PrimeVertexCurvature.vertex_curvature_set` proves the signed local curvature sum over any chosen finite set of grid vertices is at least the count of vertices with one board quadrant. This permits residue-class curvature constraints in addition to cell occupancy and boundary lengths.

The earlier consolidated boundary conditions are recorded by [Left to Solve reduction #349559](https://github.com/lefttosolve2/open-math-agents/pull/349559) and [proof #349608](https://github.com/lefttosolve2/open-math-agents/pull/349608). Those are separate accepted scoped results; the new source here is an independently replayable standalone development.

## Reproduce

This contribution uses Lean **4.33.1**, unlike most earlier snapshots. Pin Mathlib to commit `0df444a360eaa60ab8c11dca51a86af692955474`. With elan installed, from the repository root:

```sh
proof="$(pwd)/prime-square/global-topology/PrimeGlobalTopologyCycle.lean"
git clone --filter=blob:none https://github.com/leanprover-community/mathlib4.git mathlib-global-topology
cd mathlib-global-topology
git checkout 0df444a360eaa60ab8c11dca51a86af692955474
lake exe cache get
lake env lean -DautoImplicit=false -DwarningAsError=true "$proof"
```

The exact source passed that strict command against the pinned Mathlib checkout. All printed theorem axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound` (or subsets). No `sorry`, `admit`, custom axioms, or `native_decide` are used. The source SHA-256 is `e626e514f5d69c962bc66f5c38cbd59379d24d1e75ae8c2919436683bd1d9304`. Network access is needed for the pinned dependencies and cache.

The main topology argument is discrete: connect complement cells outside a tile's bounding box; any trapped component would contain an entire congruent copy with strictly smaller span, impossible. This rules out diagonal pinches. The finite seam graph has degree two at boundary vertices, producing a cycle; ray-parity invariance along the connected tile and complement forces that cycle to contain all seams. There is no assumed Jordan theorem or numerical search in this proof.

AI tools assisted development and verification. No peer-review or priority claim is made.
