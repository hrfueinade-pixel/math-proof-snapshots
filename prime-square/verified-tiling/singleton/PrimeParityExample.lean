import PrimeParityD4
namespace ParityCenter
def example19 : List IPoint :=
  [(0,0),(1,0),(2,0),(3,0),(4,0),(0,1),(4,1),
   (0,2),(1,2),(2,2),(4,2),(5,2),(6,2),(2,3),(6,3),
   (2,4),(3,4),(4,4),(5,4)]
theorem example19_size : example19.length = 19 := by decide
theorem example19_nodup : example19.Nodup := by decide

theorem example19_aligned : Aligned example19 (0,0) := by
  intro f k
  -- Every possible line index, including all four projections, lies in [-2,9].
  by_cases hk : -2 ≤ k ∧ k ≤ 9
  · have he : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases f <;> decide
  · have hh (z : IPoint) (hz : z ∈ example19) : -2 ≤ f.eval z ∧ f.eval z ≤ 9 := by
      simp [example19] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases f <;> decide
    have hfalse (z : IPoint) (hz : z ∈ example19) : line f k z = false := by
      have hb := hh z hz
      simp [line]
      omega
    have hc : line f k (0,0) = false := hfalse _ (by decide)
    rw [hits_congr_on (line f k) (fun _ => false) example19 hfalse,hits_const_false,hc]
    rfl

#print axioms example19_aligned
end ParityCenter
