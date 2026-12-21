import PrimeParityFinal
import PrimeParityExample
namespace ParityCenter

theorem hits_perm (p : α → Bool) {a b : List α} (h : a.Perm b) :
    hits p a = hits p b := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [hits,ih]
  | swap x y l => simp only [hits]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem aligned_perm {a b : List IPoint} (c : IPoint) (h : a.Perm b)
    (ha : Aligned b c) : Aligned a c := by
  intro f k
  rw [hits_perm _ h]
  exact ha f k

/-- Complete aligned-prototype obstruction for lists of actual board cells.
The permutation premise expresses an exact cover, in any ordering. All
rotations/reflections/translations are the eight signed coordinate
permutations with integer translations. The center need not be occupied.
No primality or connectedness hypothesis is needed for this obstruction. -/
theorem no_aligned_d4_tiling {τ : Type}
    (n : Nat) (hn : 1<n) (odd : n%2=1)
    (proto : List IPoint) (c : IPoint) (hproto : Aligned proto c)
    (tiles : List τ) (cells : τ → List Point) (placement : τ → Placement)
    (len : tiles.length = n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t ∈ tiles,
      ((cells t).map asIntPoint).Perm (proto.map (placement t).act)) : False := by
  let center := fun t => asNatPoint ((placement t).act c)
  have ht (t : τ) (hm : t ∈ tiles) :
      Aligned ((cells t).map asIntPoint) ((placement t).act c) :=
    aligned_perm _ (copies t hm) (aligned_transport proto c (placement t) hproto)
  have hnat (t : τ) (hm : t ∈ tiles) :
      Aligned ((cells t).map asIntPoint) (asIntPoint (center t)) := by
    change Aligned ((cells t).map asIntPoint) (asIntPoint (asNatPoint ((placement t).act c)))
    rw [asInt_asNat _ (aligned_center_nonnegative _ _ (ht t hm))]
    exact ht t hm
  apply no_aligned_square_auto_bounds n hn odd tiles cells center len (fun p => hits_perm p partition)
  · intro i t hm
    exact aligned_int_nat_x (cells t) (center t) (hnat t hm) i
  · intro i t hm
    exact aligned_int_nat_y (cells t) (center t) (hnat t hm) i
  · intro t hm
    exact aligned_int_nat_u (cells t) (center t) (hnat t hm) _
  · intro t hm
    exact aligned_int_nat_v (cells t) (center t) (hnat t hm) _

theorem example19_no_tiling {τ : Type}
    (tiles : List τ) (cells : τ → List Point) (placement : τ → Placement)
    (len : tiles.length = 19)
    (partition : (tiles.flatMap cells).Perm (square 19))
    (copies : ∀ t ∈ tiles,
      ((cells t).map asIntPoint).Perm (example19.map (placement t).act)) : False :=
  no_aligned_d4_tiling 19 (by decide) (by decide) example19 (0,0)
    example19_aligned tiles cells placement len partition copies

#print axioms no_aligned_d4_tiling
#print axioms example19_no_tiling
end ParityCenter
