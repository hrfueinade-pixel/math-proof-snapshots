import PrimeParityBoard
namespace ParityCenter

def py (i : Nat) (c : Point) : Bool := decide (c.2 = i)

/-- Every cell in a tile is in the actual square, because all singleton cell
counts agree with the square. -/
theorem partition_cell_bounds {τ : Type} (n : Nat) (tiles : List τ)
    (cells : τ → List Point)
    (partition : ∀ p : Point → Bool,
      hits p (tiles.flatMap cells) = hits p (square n))
    (t : τ) (ht : t ∈ tiles) (c : Point) (hc : c ∈ cells t) :
    c.1 < n ∧ c.2 < n := by
  have hm : c ∈ tiles.flatMap cells := List.mem_flatMap.mpr ⟨t,ht,hc⟩
  have h := hits_pos_of_mem (fun d => decide (d=c)) _ c hm (by simp)
  rw [partition] at h
  obtain ⟨e,he,eq⟩ := exists_hit _ _ h
  have heq : e=c := of_decide_eq_true eq
  subst e
  exact square_bounds n c he

/-- A center's coordinates lie in board range even if its center cell is
not occupied. The singleton parity at its own x and y forces witnesses. -/
theorem aligned_bounds {τ : Type} (n : Nat) (tiles : List τ)
    (cells : τ → List Point) (center : τ → Point)
    (partition : ∀ p : Point → Bool,
      hits p (tiles.flatMap cells) = hits p (square n))
    (alignX : ∀ i t, t ∈ tiles →
      hits (px i) (cells t) % 2 = (if px i (center t) then 1 else 0))
    (alignY : ∀ i t, t ∈ tiles →
      hits (py i) (cells t) % 2 = (if py i (center t) then 1 else 0)) :
    ∀ t ∈ tiles, (center t).1 < n ∧ (center t).2 < n := by
  intro t ht
  have ax := alignX (center t).1 t ht
  have ay := alignY (center t).2 t ht
  simp [px] at ax
  simp [py] at ay
  have hx : 0 < hits (px (center t).1) (cells t) := by omega
  have hy : 0 < hits (py (center t).2) (cells t) := by omega
  obtain ⟨a,ha,ea⟩ := exists_hit _ _ hx
  obtain ⟨b,hb,eb⟩ := exists_hit _ _ hy
  have ba := partition_cell_bounds n tiles cells partition t ht a ha
  have bb := partition_cell_bounds n tiles cells partition t ht b hb
  simp only [px,py,decide_eq_true_eq] at ea eb
  omega

/-- Complete oriented aligned parity-center theorem on the actual square;
congruence/D4 invariance is external: every oriented tile has the stated
singletons, and list union has the square's exact singleton counts. -/
theorem no_aligned_square_auto_bounds {τ : Type}
    (n : Nat) (hn : 1<n) (odd : n%2=1)
    (tiles : List τ) (cells : τ → List Point) (center : τ → Point)
    (len : tiles.length = n)
    (partition : ∀ p : Point → Bool,
      hits p (tiles.flatMap cells) = hits p (square n))
    (alignX : ∀ i t, t ∈ tiles →
      hits (px i) (cells t) % 2 = (if px i (center t) then 1 else 0))
    (alignY : ∀ i t, t ∈ tiles →
      hits (py i) (cells t) % 2 = (if py i (center t) then 1 else 0))
    (alignU : ∀ t ∈ tiles,
      hits (pu (2*(n-1))) (cells t) % 2 =
        (if pu (2*(n-1)) (center t) then 1 else 0))
    (alignV : ∀ t ∈ tiles,
      hits (pv (n-1)) (cells t) % 2 =
        (if pv (n-1) (center t) then 1 else 0)) : False :=
  no_aligned_square n hn odd tiles cells center len
    (aligned_bounds n tiles cells center partition alignX alignY)
    partition alignX alignU alignV

#print axioms no_aligned_square_auto_bounds
end ParityCenter

