import PrimeParityCenter
namespace ParityCenter

theorem hits_map (p : β → Bool) (f : α → β) (l : List α) :
    hits p (l.map f) = hits (fun a => p (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits, ih]

theorem hits_const_true (l : List α) : hits (fun _ : α => true) l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits, ih, Nat.add_comm]

theorem hits_const_false (l : List α) : hits (fun _ : α => false) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits, ih]

theorem hits_congr_on (p q : α → Bool) (l : List α)
    (h : ∀ a ∈ l, p a = q a) : hits p l = hits q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp [hits,ha,ht]

def rectangle (l r : List Nat) : List Point :=
  l.flatMap fun x => r.map fun y => (x,y)

def square (n : Nat) : List Point := rectangle (List.range n) (List.range n)

theorem hits_rectangle_prod (l r : List Nat) (p q : Nat → Bool) :
    hits (fun xy : Point => p xy.1 && q xy.2) (rectangle l r) =
      hits p l * hits q r := by
  induction l with
  | nil => simp [rectangle,hits]
  | cons a l ih =>
    change hits (fun xy : Point => p xy.1 && q xy.2) ((r.map (fun y => (a,y))) ++ rectangle l r) = _
    rw [hits_append,hits_map,ih]
    by_cases ha : p a = true
    · simp [hits,ha,Nat.add_mul]
    · have hn : p a = false := by cases h : p a <;> simp_all
      simp [hits,hn,hits_const_false]

theorem hits_range_eq (n i : Nat) :
    hits (fun x => decide (x=i)) (List.range n) = if i<n then 1 else 0 := by
  induction n with
  | zero => simp [List.range,List.range.loop,hits]
  | succ n ih =>
    rw [List.range_succ,hits_append,ih]
    simp only [hits,decide_eq_true_eq,Nat.add_zero]
    split <;> split <;> split <;> omega

theorem square_bounds (n : Nat) (c : Point) (hc : c ∈ square n) :
    c.1 < n ∧ c.2 < n := by
  unfold square rectangle at hc
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  exact ⟨List.mem_range.mp ha,List.mem_range.mp hb⟩

theorem square_x (n i : Nat) (hi : i<n) :
    hits (px i) (square n) = n := by
  have h := hits_rectangle_prod (List.range n) (List.range n)
    (fun x => decide (x=i)) (fun _ => true)
  simp only [Bool.and_true,hits_const_true,List.length_range,hits_range_eq,hi,if_true,Nat.one_mul] at h
  exact h

theorem square_corner (n a b : Nat) (ha : a<n) (hb : b<n) :
    hits (fun c : Point => decide (c.1=a) && decide (c.2=b)) (square n) = 1 := by
  have h := hits_rectangle_prod (List.range n) (List.range n)
    (fun x => decide (x=a)) (fun y => decide (y=b))
  simp only [hits_range_eq,ha,hb,if_true,Nat.one_mul] at h
  exact h

theorem square_u_extreme (n : Nat) (hn : 0<n) :
    hits (pu (2*(n-1))) (square n) = 1 := by
  rw [hits_congr_on (pu (2*(n-1)))
    (fun c : Point => decide (c.1=n-1) && decide (c.2=n-1)) (square n)]
  · exact square_corner n (n-1) (n-1) (by omega) (by omega)
  · intro c hc
    have hb := square_bounds n c hc
    by_cases he : c.1+c.2=2*(n-1)
    · have h1 : c.1=n-1 := by omega
      have h2 : c.2=n-1 := by omega
      simp [pu,he,h1,h2]; omega
    · by_cases h1 : c.1=n-1
      · have h2 : c.2≠n-1 := by omega
        simp [pu,he,h1,h2]; omega
      · simp [pu,he,h1]

theorem square_v_extreme (n : Nat) (hn : 0<n) :
    hits (pv (n-1)) (square n) = 1 := by
  rw [hits_congr_on (pv (n-1))
    (fun c : Point => decide (c.1=n-1) && decide (c.2=0)) (square n)]
  · exact square_corner n (n-1) 0 (by omega) hn
  · intro c hc
    have hb := square_bounds n c hc
    by_cases he : c.1=c.2+(n-1)
    · have h1 : c.1=n-1 := by omega
      have h2 : c.2=0 := by omega
      simp [pv,he,h1,h2]
    · by_cases h1 : c.1=n-1
      · have h2 : c.2≠0 := by omega
        simp [pv,he,h1,h2]
      · simp [pv,he,h1]

theorem no_aligned_square (n : Nat) (hn : 1<n) (odd : n%2=1)
    (tiles : List τ) (cells : τ → List Point) (center : τ → Point)
    (len : tiles.length = n)
    (bounds : ∀ t ∈ tiles, (center t).1 < n ∧ (center t).2 < n)
    (partition : ∀ p : Point → Bool,
      hits p (tiles.flatMap cells) = hits p (square n))
    (alignX : ∀ i t, t ∈ tiles →
      hits (px i) (cells t) % 2 = if px i (center t) then 1 else 0)
    (alignU : ∀ t ∈ tiles,
      hits (pu (2*(n-1))) (cells t) % 2 =
        if pu (2*(n-1)) (center t) then 1 else 0)
    (alignV : ∀ t ∈ tiles,
      hits (pv (n-1)) (cells t) % 2 =
        if pv (n-1) (center t) then 1 else 0) : False := by
  apply no_aligned_partition n hn tiles cells center (square n) len bounds partition
  · intro i hi
    rw [square_x n i hi]
    exact odd
  · rw [square_u_extreme n (by omega)]
  · rw [square_v_extreme n (by omega)]
  · exact alignX
  · exact alignU
  · exact alignV

#print axioms no_aligned_square
end ParityCenter

