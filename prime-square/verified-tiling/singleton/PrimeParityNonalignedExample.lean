import PrimeParitySingleton
namespace ParityCenter
def nonaligned19 : List IPoint :=
  [(-2,-1),(-1,-1),(0,-1),(1,-1),(2,-1),(3,-1),
   (-3,0),(2,0),(3,0),(-3,1),(-2,1),(-1,1),(2,1),
   (-1,2),(0,2),(1,2),(2,2),(-1,3),(0,3)]
theorem nonaligned19_size : nonaligned19.length=19 := by decide
theorem nonaligned19_nodup : nonaligned19.Nodup := by decide
theorem nonaligned19_split : SplitCentered nonaligned19 (0,0) (8,0) := by
  intro f k
  by_cases hk : -6 ≤ k ∧ k ≤ 6
  · have he : k = -6 ∨ k = -5 ∨ k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k=5 ∨ k=6 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases f <;> decide
  · have hh (z : IPoint) (hz : z ∈ nonaligned19) : -6 ≤ f.eval z ∧ f.eval z ≤ 6 := by
      simp [nonaligned19] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases f <;> decide
    have hfalse (z : IPoint) (hz : z ∈ nonaligned19) : line f k z = false := by
      have hb := hh z hz
      simp [line]
      omega
    have hf : splitLine (0,0) (8,0) f k = false := by
      cases f <;> simp [splitLine] <;> omega
    rw [hits_congr_on (line f k) (fun _ => false) nonaligned19 hfalse,hits_const_false,hf]
    rfl

theorem nonaligned19_distinct_centers : ((8,0) : IPoint) ≠ doubled (0,0) := by decide
theorem nonaligned19_no_tiling {τ : Type}
    (tiles : List τ) (cells : τ → List Point) (placement : τ → Placement)
    (len : tiles.length = 19) (partition : (tiles.flatMap cells).Perm (square 19))
    (copies : ∀ t ∈ tiles,
      ((cells t).map asIntPoint).Perm (nonaligned19.map (placement t).act)) : False :=
  no_split_d4_tiling 19 (by decide) (by decide) nonaligned19 (0,0) (8,0)
    nonaligned19_split tiles cells placement len partition copies
#print axioms nonaligned19_split
#print axioms nonaligned19_no_tiling
end ParityCenter
