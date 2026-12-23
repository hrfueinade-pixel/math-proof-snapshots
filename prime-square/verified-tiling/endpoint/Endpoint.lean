import Lean
namespace Endpoint
abbrev Aff := Int × Int
structure Poly where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
deriving DecidableEq, Repr
def Aff.eval (a : Aff) (t : Int) := a.1 + a.2*t
def Poly.eval (p : Poly) (t : Int) :=
  p.c0 + p.c1*t + p.c2*(t*t) + p.c3*(t*t*t)
def Poly.zero : Poly := ⟨0,0,0,0⟩
def Poly.add (p q : Poly) : Poly :=
  ⟨p.c0+q.c0,p.c1+q.c1,p.c2+q.c2,p.c3+q.c3⟩
def Poly.mul2 (a b : Aff) : Poly :=
  ⟨a.1*b.1, a.1*b.2+a.2*b.1,a.2*b.2,0⟩
def Poly.mul3 (a b c : Aff) : Poly :=
  ⟨a.1*b.1*c.1,
   a.1*b.1*c.2+a.1*b.2*c.1+a.2*b.1*c.1,
   a.1*b.2*c.2+a.2*b.1*c.2+a.2*b.2*c.1,
   a.2*b.2*c.2⟩
theorem eval_zero (t : Int) : Poly.zero.eval t = 0 := by simp [Poly.zero, Poly.eval]
theorem eval_add (p q : Poly) (t : Int) : (p.add q).eval t = p.eval t + q.eval t := by
  simp only [Poly.add, Poly.eval, Int.add_mul]
  ac_rfl
theorem eval_mul2 (a b : Aff) (t : Int) :
  (Poly.mul2 a b).eval t = a.eval t*b.eval t := by
  simp [Poly.mul2,Poly.eval,Aff.eval,Int.mul_add,Int.add_mul]
  ac_rfl
theorem eval_mul3 (a b c : Aff) (t : Int) :
  (Poly.mul3 a b c).eval t = a.eval t*b.eval t*c.eval t := by
  simp [Poly.mul3,Poly.eval,Aff.eval,Int.mul_add,Int.add_mul]
  ac_rfl
def Poly.nonpos (p : Poly) : Prop := p.c0≤0 ∧ p.c1≤0 ∧ p.c2≤0 ∧ p.c3≤0
instance (p : Poly) : Decidable p.nonpos := by unfold Poly.nonpos; infer_instance
theorem eval_nonpos (p : Poly) (h : p.nonpos) (t : Int) (ht : 0≤t) : p.eval t ≤ 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  have ht2 := Int.mul_nonneg ht ht
  have ht3 := Int.mul_nonneg ht2 ht
  have a := Int.mul_nonpos_of_nonpos_of_nonneg h1 ht
  have b := Int.mul_nonpos_of_nonpos_of_nonneg h2 ht2
  have c := Int.mul_nonpos_of_nonpos_of_nonneg h3 ht3
  unfold Poly.eval
  omega
def Poly.sum (ps : List Poly) : Poly := ps.foldr Poly.add Poly.zero
theorem eval_sum (ps : List Poly) (t : Int) :
    (Poly.sum ps).eval t = (ps.map (fun p => p.eval t)).sum := by
  induction ps with
  | nil => exact eval_zero t
  | cons p ps ih =>
    simp only [Poly.sum, List.foldr_cons,List.map_cons,List.sum_cons] at ih ⊢
    rw [eval_add,ih]
structure Certificate where
  size : Nat
  counts : List Aff
  weights : List (List Aff)
  longs : List (List Aff)
  shorts : List (List Aff)
  pairs : List (Nat × Nat)
def Certificate.weight (c : Certificate) (i j : Nat) : Aff :=
  ((c.weights.getD (min i j) []).getD (max i j) (0,0))
def Certificate.count (c : Certificate) (i : Nat) : Aff := c.counts.getD i (0,0)
def Certificate.long (c : Certificate) (h i : Nat) : Aff :=
  (c.longs.getD h []).getD i (0,0)
def Certificate.short (c : Certificate) (h i : Nat) : Aff :=
  (c.shorts.getD h []).getD i (0,0)
def Certificate.placeTerms (c : Certificate) (h a b : Nat) : List Poly :=
  (List.range c.size).flatMap fun i =>
    [Poly.mul2 (c.long h i) (c.weight i a), Poly.mul2 (c.short h i) (c.weight i b)]
def Certificate.place (c : Certificate) (h a b : Nat) : Poly :=
  Poly.sum (c.placeTerms h a b)
def Certificate.places (c : Certificate) : List Poly :=
  (List.range c.longs.length).flatMap fun h =>
    c.pairs.map fun ab => c.place h ab.1 ab.2
def Certificate.boardTerms (c : Certificate) : List Poly :=
  (List.range c.size).flatMap fun i =>
    (List.range c.size).map fun j => Poly.mul3 (c.count i) (c.count j) (c.weight i j)
def Certificate.board (c : Certificate) : Poly := Poly.sum c.boardTerms
theorem place_nonpos (c : Certificate) (hc : c.places.all (fun p => decide p.nonpos) = true)
    (h a b : Nat) (hh : h<c.longs.length) (hab : (a,b)∈c.pairs)
    (t : Int) (ht : 0≤t) : (c.place h a b).eval t ≤ 0 := by
  have hp : c.place h a b ∈ c.places := by
    apply List.mem_flatMap.mpr
    exact ⟨h, List.mem_range.mpr hh, List.mem_map.mpr ⟨(a,b),hab,rfl⟩⟩
  exact eval_nonpos _ (of_decide_eq_true (List.all_eq_true.mp hc _ hp)) _ ht
theorem placeEval (c : Certificate) (h a b : Nat) (t : Int) :
    (c.place h a b).eval t =
    ((List.range c.size).flatMap fun i =>
      [(c.long h i).eval t * (c.weight i a).eval t,
       (c.short h i).eval t * (c.weight i b).eval t]).sum := by
  simp only [Certificate.place, eval_sum, Certificate.placeTerms, List.map_flatMap]
  simp [eval_mul2]
theorem boardEval (c : Certificate) (t : Int) :
    c.board.eval t =
    ((List.range c.size).flatMap fun i =>
       (List.range c.size).map fun j => (c.count i).eval t * (c.count j).eval t *
          (c.weight i j).eval t).sum := by
  simp only [Certificate.board, eval_sum, Certificate.boardTerms, List.map_flatMap, List.map_map, Function.comp_def]
  simp [eval_mul3]
def cert2 : Certificate := ⟨5, [(2, 0), (2, 0), (2, 0), (1, 1), (2, 1)], [[(256, 2055), (2304, 906), (1408, 1672), (-2112, -44), (256, 44)], [(2304, 906), (-6080, -5399), (256, 1289), (8768, 5782), (-4032, -5782)], [(1408, 1672), (256, 1289), (10688, 7977), (1984, 5782), (-10624, -5782)], [(-2112, -44), (8768, 5782), (1984, 5782), (-16192, 44), (4672, -44)], [(256, 44), (-4032, -5782), (-10624, -5782), (4672, -44), (6848, 44)]], [[(1, 0), (1, 0), (2, 0), (1, 1), (2, 1)], [(0, 0), (2, 0), (2, 0), (1, 1), (2, 1)], [(1, 0), (1, 0), (2, 0), (1, 1), (2, 1)]], [[(1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (0, 0), (1, 0)]], [(0, 1), (1, 2), (2, 4), (3, 4), (1, 0), (2, 1), (4, 2), (4, 3)]⟩
theorem poly2_board : cert2.board = ⟨448,3432,0,0⟩ := by decide
theorem poly2_places : cert2.places.all (fun p => decide p.nonpos) = true := by decide
def cert3 : Certificate := ⟨7, [(2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, 1), (2, 1)], [[(-96, 9), (912, 617), (-174, 71), (-408, -283), (1068, 1002), (-1086, 168), (-18, -168)], [(912, 617), (-2430, -2004), (678, 524), (990, 555), (-2430, -2004), (1878, -586), (600, 586)], [(-174, 71), (678, 524), (138, -2), (-642, -345), (1380, 1002), (-774, 418), (-642, -418)], [(-408, -283), (990, 555), (-642, -345), (-720, -210), (990, 555), (-462, 418), (-330, -418)], [(1068, 1002), (-2430, -2004), (1380, 1002), (990, 555), (-1728, -1307), (318, -586), (600, 586)], [(-1086, 168), (1878, -586), (-774, 418), (-462, 418), (318, -586), (6, -168), (162, 168)], [(-18, -168), (600, 586), (-642, -418), (-330, -418), (600, 586), (162, 168), (-330, -168)]], [[(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 1), (2, 1)], [(0, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 1), (2, 1)], [(0, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 1), (2, 1)], [(1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (1, 1), (2, 1)]], [[(1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (1, 0)]], [(0, 1), (1, 2), (2, 3), (3, 4), (4, 6), (5, 6), (1, 0), (2, 1), (3, 2), (4, 3), (6, 4), (6, 5)]⟩
theorem poly3_board : cert3.board = ⟨78,0,0,0⟩ := by decide
theorem poly3_places : cert3.places.all (fun p => decide p.nonpos) = true := by decide
theorem certified2 (t : Int) (ht : 0≤t) :
    0 < cert2.board.eval t ∧ ∀ h a b, h<cert2.longs.length → (a,b)∈cert2.pairs →
    (cert2.place h a b).eval t ≤ 0 := by
  constructor
  · rw [poly2_board]
    simp [Poly.eval]
    omega
  · exact fun h a b hh hab => place_nonpos cert2 poly2_places h a b hh hab t ht
theorem certified3 (t : Int) (ht : 0≤t) :
    0 < cert3.board.eval t ∧ ∀ h a b, h<cert3.longs.length → (a,b)∈cert3.pairs →
    (cert3.place h a b).eval t ≤ 0 := by
  constructor
  · rw [poly3_board]
    simp [Poly.eval]
  · exact fun h a b hh hab => place_nonpos cert3 poly3_places h a b hh hab t ht

-- The weighted partition contradiction itself, independent of certificate geometry.
def wt (w : α → Int) (cells : List α) : Int := (cells.map w).sum
theorem wt_perm (w : α → Int) {A B : List α} (p : A.Perm B) : wt w A = wt w B := by
  induction p with
  | nil => rfl
  | cons x _ ih =>
    simp [wt] at ih ⊢
    exact ih
  | swap x y l => simp [wt, Int.add_assoc, Int.add_left_comm, Int.add_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
theorem sum_append_int (a b : List Int) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons,ih,Int.add_assoc]
theorem wt_flatten (w : α → Int) (tiles : List (List α)) :
    wt w tiles.flatten = (tiles.map (wt w)).sum := by
  induction tiles with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    simp [wt, List.map_append, sum_append_int]
theorem sum_nonpos (ls : List Int) (h : ∀ x∈ls, x ≤ 0) : ls.sum ≤ 0 := by
  induction ls with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons]
    omega
theorem weighted_contradiction (w : α → Int) (board : List α) (tiles : List (List α))
    (partition : tiles.flatten.Perm board)
    (boardPos : 0 < wt w board)
    (tileNonpos : ∀ tile∈tiles, wt w tile ≤ 0) : False := by
  have hp := wt_perm w partition
  have hsum := sum_nonpos (tiles.map (wt w)) (by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    exact tileNonpos l hl)
  rw [← wt_flatten] at hsum
  omega

-- Integer-scaled rational covers: every cell is covered exactly D times.
theorem scaled_weighted_contradiction (w : α → Int) (board : List α)
    (tiles : List (List α)) (D : Nat) (hD : 0<D)
    (partition : tiles.flatten.Perm ((List.replicate D board).flatten))
    (boardPos : 0 < wt w board)
    (tileNonpos : ∀ tile∈tiles, wt w tile ≤ 0) : False := by
  apply weighted_contradiction w ((List.replicate D board).flatten) tiles partition _ tileNonpos
  rw [wt_flatten,List.map_replicate]
  generalize hz : wt w board = z at boardPos ⊢
  clear partition
  induction D with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using boardPos
    | succ n =>
      have hs := ih (by omega)
      change 0 < z + (List.replicate (n+1) z).sum
      omega

-- Numeric certificate totals combined with abstract coverage; geometry remains a separate obligation.
theorem obstruct_from_certificate (c : Certificate) (t : Int) (w : α → Int) (board : List α)
    (tiles : List (List α)) (D : Nat) (hD : 0<D)
    (partition : tiles.flatten.Perm ((List.replicate D board).flatten))
    (boardEvalEq : wt w board = c.board.eval t)
    (boardPositive : 0<c.board.eval t)
    (placementEq : ∀ tile∈tiles, ∃ h a b, h<c.longs.length ∧ (a,b)∈c.pairs ∧
      wt w tile = (c.place h a b).eval t)
    (placementNonpos : ∀ h a b, h<c.longs.length → (a,b)∈c.pairs →
      (c.place h a b).eval t ≤ 0) : False := by
  apply scaled_weighted_contradiction w board tiles D hD partition
  · rwa [boardEvalEq]
  intro tile htile
  obtain ⟨h,a,b,hh,hab,heq⟩ := placementEq tile htile
  rw [heq]
  exact placementNonpos h a b hh hab
end Endpoint
#print axioms Endpoint.placeEval
#print axioms Endpoint.boardEval
#print axioms Endpoint.certified2
#print axioms Endpoint.certified3
#print axioms Endpoint.weighted_contradiction
#print axioms Endpoint.scaled_weighted_contradiction
#print axioms Endpoint.obstruct_from_certificate
