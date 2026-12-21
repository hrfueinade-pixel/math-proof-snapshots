import PrimeParityD4
namespace ParityCenter

def asIntPoint (c : Point) : IPoint := (Int.ofNat c.1,Int.ofNat c.2)
def asNatPoint (c : IPoint) : Point := (c.1.toNat,c.2.toNat)

theorem aligned_center_nonnegative (s : List Point) (c : IPoint)
    (h : Aligned (s.map asIntPoint) c) : 0 ≤ c.1 ∧ 0 ≤ c.2 := by
  have hx : hits (line .X c.1) (s.map asIntPoint) % 2 = 1 := by
    have h' := h .X c.1
    simp only [line, Form.eval, decide_true, if_true] at h' ⊢
    exact h'
  have hy : hits (line .Y c.2) (s.map asIntPoint) % 2 = 1 := by
    have h' := h .Y c.2
    simp only [line, Form.eval, decide_true, if_true] at h' ⊢
    exact h'
  obtain ⟨a,ha,ea⟩ := exists_hit (line .X c.1) (s.map asIntPoint) (by omega)
  obtain ⟨b,hb,eb⟩ := exists_hit (line .Y c.2) (s.map asIntPoint) (by omega)
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
  simp only [line, Form.eval, asIntPoint, decide_eq_true_eq, Int.ofNat_eq_coe] at ea eb
  exact ⟨ea ▸ Int.ofNat_nonneg _, eb ▸ Int.ofNat_nonneg _⟩

theorem asInt_asNat (c : IPoint) (h : 0 ≤ c.1 ∧ 0 ≤ c.2) :
    asIntPoint (asNatPoint c) = c := by
  apply Prod.ext
  · exact Int.toNat_of_nonneg h.1
  · exact Int.toNat_of_nonneg h.2

theorem line_nat_x (i : Nat) (z : Point) :
    line .X (Int.ofNat i) (asIntPoint z) = px i z := by
  simp [line,Form.eval,asIntPoint,px,Int.ofNat_eq_coe]
  omega
theorem line_nat_y (i : Nat) (z : Point) :
    line .Y (Int.ofNat i) (asIntPoint z) = py i z := by
  simp [line,Form.eval,asIntPoint,py,Int.ofNat_eq_coe]
  omega
theorem line_nat_u (i : Nat) (z : Point) :
    line .U (Int.ofNat i) (asIntPoint z) = pu i z := by
  simp [line,Form.eval,asIntPoint,pu,Int.ofNat_eq_coe]
  omega
theorem line_nat_v (i : Nat) (z : Point) :
    line .V (Int.ofNat i) (asIntPoint z) = pv i z := by
  simp [line,Form.eval,asIntPoint,pv,Int.ofNat_eq_coe]
  omega

theorem aligned_int_nat_x (s : List Point) (c : Point)
    (h : Aligned (s.map asIntPoint) (asIntPoint c)) (i : Nat) :
    hits (px i) s % 2 = (if px i c then 1 else 0) := by
  have h' := h .X (Int.ofNat i)
  rw [hits_map] at h'
  simpa only [line_nat_x] using h'
theorem aligned_int_nat_y (s : List Point) (c : Point)
    (h : Aligned (s.map asIntPoint) (asIntPoint c)) (i : Nat) :
    hits (py i) s % 2 = (if py i c then 1 else 0) := by
  have h' := h .Y (Int.ofNat i)
  rw [hits_map] at h'
  simpa only [line_nat_y] using h'
theorem aligned_int_nat_u (s : List Point) (c : Point)
    (h : Aligned (s.map asIntPoint) (asIntPoint c)) (i : Nat) :
    hits (pu i) s % 2 = (if pu i c then 1 else 0) := by
  have h' := h .U (Int.ofNat i)
  rw [hits_map] at h'
  simpa only [line_nat_u] using h'
theorem aligned_int_nat_v (s : List Point) (c : Point)
    (h : Aligned (s.map asIntPoint) (asIntPoint c)) (i : Nat) :
    hits (pv i) s % 2 = (if pv i c then 1 else 0) := by
  have h' := h .V (Int.ofNat i)
  rw [hits_map] at h'
  simpa only [line_nat_v] using h'

/-- No aligned prototype has a partition of an odd square by exactly n
signed-permutation translates. Each copy's center is derived, not assumed
in the board. Congruent copies are represented by explicit placement maps. -/
theorem no_aligned_square_d4 {τ : Type}
    (n : Nat) (hn : 1<n) (odd : n%2=1)
    (proto : List IPoint) (c : IPoint) (hproto : Aligned proto c)
    (tiles : List τ) (cells : τ → List Point) (placement : τ → Placement)
    (len : tiles.length = n)
    (partition : ∀ p : Point → Bool,
      hits p (tiles.flatMap cells) = hits p (square n))
    (copies : ∀ t ∈ tiles,
      (cells t).map asIntPoint = proto.map (placement t).act) : False := by
  let center := fun t => asNatPoint ((placement t).act c)
  have ht (t : τ) (hm : t ∈ tiles) :
      Aligned ((cells t).map asIntPoint) ((placement t).act c) := by
    rw [copies t hm]
    exact aligned_transport proto c (placement t) hproto
  have hnat (t : τ) (hm : t ∈ tiles) :
      Aligned ((cells t).map asIntPoint) (asIntPoint (center t)) := by
    change Aligned ((cells t).map asIntPoint) (asIntPoint (asNatPoint ((placement t).act c)))
    rw [asInt_asNat _ (aligned_center_nonnegative _ _ (ht t hm))]
    exact ht t hm
  apply no_aligned_square_auto_bounds n hn odd tiles cells center len partition
  · intro i t hm
    exact aligned_int_nat_x (cells t) (center t) (hnat t hm) i
  · intro i t hm
    exact aligned_int_nat_y (cells t) (center t) (hnat t hm) i
  · intro t hm
    exact aligned_int_nat_u (cells t) (center t) (hnat t hm) _
  · intro t hm
    exact aligned_int_nat_v (cells t) (center t) (hnat t hm) _

#print axioms no_aligned_square_d4
end ParityCenter

