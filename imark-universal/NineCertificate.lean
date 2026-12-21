import Init

namespace IMarkNine

/-- The exact forcing certificate. Each of the eight iff hypotheses
describes the complete list of legal follower positions; each implication
needs only the indicated single legal edge. -/
theorem zero_candidate (g : Nat → Nat) (M : Nat)
    (h89 : g (3780*M+89) = 0 ↔ g (3780*M+88) ≠ 0)
    (h111 : g (3780*M+111) = 0 ↔
      g (3780*M+110) ≠ 0 ∧ g (1260*M+37) ≠ 0)
    (h38 : g (1260*M+37) = 0 → g (1260*M+38) ≠ 0)
    (h87edge : g (3780*M+88) = 0 → g (3780*M+87) ≠ 0)
    (h114 : g (3780*M+114) = 0 ↔
      g (3780*M+113) ≠ 0 ∧ g (1260*M+38) ≠ 0 ∧ g (1890*M+57) ≠ 0)
    (h19edge : g (1890*M+57) = 0 → g (630*M+19) ≠ 0)
    (h19 : g (630*M+19) = 0 ↔ g (630*M+18) ≠ 0)
    (h87 : g (3780*M+87) = 0 ↔ g (3780*M+86) ≠ 0 ∧ g (1260*M+29) ≠ 0)
    (h30 : g (1260*M+29) = 0 → g (1260*M+30) ≠ 0)
    (h31 : g (1260*M+31) = 0 ↔ g (1260*M+30) ≠ 0)
    (h32 : g (1260*M+31) = 0 → g (1260*M+32) ≠ 0)
    (h17edge : g (630*M+18) = 0 → g (630*M+17) ≠ 0)
    (h96 : g (3780*M+96) = 0 ↔
      g (3780*M+95) ≠ 0 ∧ g (1260*M+32) ≠ 0 ∧ g (1890*M+48) ≠ 0)
    (h16 : g (1890*M+48) = 0 → g (630*M+16) ≠ 0)
    (h17 : g (630*M+17) = 0 ↔ g (630*M+16) ≠ 0) :
    ∃ t, t ∈ ([86,89,95,96,110,111,113,114] : List Nat) ∧ g (3780*M+t) = 0 := by
  apply Classical.byContradiction
  intro absent
  have nz (t) (ht : t ∈ ([86,89,95,96,110,111,113,114] : List Nat)) :
      g (3780*M+t) ≠ 0 := fun h => absent ⟨t, ht, h⟩
  have z88 : g (3780*M+88) = 0 := by
    apply Classical.byContradiction
    intro h
    exact nz 89 (by decide) (h89.mpr h)
  have z37 : g (1260*M+37) = 0 := by
    apply Classical.byContradiction
    intro h
    exact nz 111 (by decide) (h111.mpr ⟨nz 110 (by decide), h⟩)
  have z57 : g (1890*M+57) = 0 := by
    apply Classical.byContradiction
    intro h
    exact nz 114 (by decide) (h114.mpr ⟨nz 113 (by decide), h38 z37, h⟩)
  have z18 : g (630*M+18) = 0 := by
    apply Classical.byContradiction
    intro h
    exact h19edge z57 (h19.mpr h)
  have z29 : g (1260*M+29) = 0 := by
    apply Classical.byContradiction
    intro h
    exact h87edge z88 (h87.mpr ⟨nz 86 (by decide), h⟩)
  have z48 : g (1890*M+48) = 0 := by
    apply Classical.byContradiction
    intro h
    exact nz 96 (by decide) (h96.mpr ⟨nz 95 (by decide), h32 (h31.mpr (h30 z29)), h⟩)
  exact h17edge z18 (h17.mpr (h16 z48))

end IMarkNine
