import Geometry
namespace Endpoint
abbrev Cell := Nat × Nat
def square (n : Nat) : List Cell := (List.range n).flatMap fun x => (List.range n).map fun y => (x,y)
def row (h len y : Nat) : List Cell := (List.range' h len).map fun x => (x,y)
def canon (n d h y : Nat) : List Cell := row h (n-d) y ++ row h d (y+1)
def boardWeight (c : Certificate) (cs : List Nat) (t : Nat) (p : Cell) : Int :=
  (c.weight (classAt cs p.1) (classAt cs p.2)).eval t
theorem rowWeight (c : Certificate) (cs : List Nat) (t h len y : Nat)
    (hb : h+len≤cs.length) :
    wt (boardWeight c cs t) (row h len y) =
    sumClass (fun i => (c.weight i (classAt cs y)).eval t) ((cs.drop h).take len) := by
  unfold wt row boardWeight sumClass
  rw [←classAt_slice cs h len hb]
  simp [List.map_map,Function.comp_def]
theorem boardWeight_sum (c : Certificate) (cs : List Nat) (t : Nat) :
    wt (boardWeight c cs t) (square cs.length) =
    sumClass (fun i=>sumClass (fun j=>(c.weight i j).eval t) cs) cs := by
  unfold wt square boardWeight sumClass
  simp only [List.map_flatMap,sum_map_flatMap,List.map_map,Function.comp_def]
  calc
    _ = ((List.range cs.length).map fun x =>
        (cs.map fun j => (c.weight (classAt cs x) j).eval t).sum).sum := by
      congr 1
      apply List.map_congr_left
      intro x hx
      have eq := congrArg (fun ls : List Nat => (ls.map fun j => (c.weight (classAt cs x) j).eval t).sum) (classAt_range cs)
      simpa [List.map_map,Function.comp_def] using eq
    _ = _ := by
      have eq := congrArg (fun ls : List Nat => (ls.map fun i =>
        (cs.map fun j => (c.weight i j).eval t).sum).sum) (classAt_range cs)
      simpa [List.map_map,Function.comp_def] using eq
theorem wt_append (w : α → Int) (l r : List α) : wt w (l++r)=wt w l + wt w r := by
  simp [wt,List.map_append,sum_append_int]
theorem adj_classAt (pairs : List (Nat×Nat)) (cs : List Nat) (h : adjOK pairs cs = true)
    (y : Nat) (hy : y+1<cs.length) : (classAt cs y,classAt cs (y+1))∈pairs := by
  have h0 : y<cs.length := by omega
  apply adj_at pairs cs h y <;> simp [classAt,List.getElem?_eq_getElem h0,List.getElem?_eq_getElem hy]

theorem canon_weight (c : Certificate) (d k h y t : Nat) (hd : d≤k)
    (hd2 : 2*d≤k+1) (hh : h≤d)
    (longEq : ∀ f, sumClass f (longClass d k h t) = longSum c h t f)
    (shortEq : ∀ f, sumClass f (shortClass d k h) = shortSum c h t f) :
    wt (boardWeight c (classes k t) t) (canon (classes k t).length d h y) =
      (c.place h (classAt (classes k t) y) (classAt (classes k t) (y+1))).eval t := by
  unfold canon
  rw [wt_append,rowWeight _ _ _ _ _ _ (by rw [classes_len]; omega), rowWeight _ _ _ _ _ _ (by rw [classes_len]; omega)]
  simp only [classes_len]
  rw [class_long_slice d k h t hd hh,class_short_slice d k h t hd2 hh]
  exact place_class_eval c _ _ h _ _ t longEq shortEq

theorem canon_nonpos2 (t h y : Nat) (hh : h≤2) (hy : y+1<(classes 3 t).length) :
    wt (boardWeight cert2 (classes 3 t) t) (canon (classes 3 t).length 2 h y) ≤ 0 := by
  rw [canon_weight cert2 2 3 h y t (by decide) (by decide) hh
    (long2_sum h t (by omega)) (short2_sum h t (by omega))]
  exact (certified2 t (by omega)).2 h _ _ (by change h<3; omega)
    (adj_classAt cert2.pairs _ (adjOK2 t) y hy)
theorem canon_nonpos3 (t h y : Nat) (hh : h≤3) (hy : y+1<(classes 5 t).length) :
    wt (boardWeight cert3 (classes 5 t) t) (canon (classes 5 t).length 3 h y) ≤ 0 := by
  rw [canon_weight cert3 3 5 h y t (by decide) (by decide) hh
    (long3_sum h t (by omega)) (short3_sum h t (by omega))]
  exact (certified3 t (by omega)).2 h _ _ (by change h<4; omega)
    (adj_classAt cert3.pairs _ (adjOK3 t) y hy)
def reflect (n : Nat) (b : Bool) (x : Nat) := if b then n-1-x else x
def act (n : Nat) (sx sy swap : Bool) (p : Cell) : Cell :=
  let p' := (reflect n sx p.1,reflect n sy p.2)
  if swap then (p'.2,p'.1) else p'
theorem classAt_reflect_bool (cs : List Nat) (pal : cs.reverse=cs) (b : Bool)
    (x : Nat) (hx : x<cs.length) :
    classAt cs (reflect cs.length b x) = classAt cs x := by
  cases b
  · rfl
  · exact classAt_reflect cs pal x hx
theorem weight_symm (c : Certificate) (i j : Nat) : c.weight i j = c.weight j i := by
  simp [Certificate.weight,Nat.min_comm,Nat.max_comm]
theorem weight_act (c : Certificate) (cs : List Nat) (t : Nat)
    (pal : cs.reverse=cs) (sx sy swap : Bool) (p : Cell)
    (hx : p.1<cs.length) (hy : p.2<cs.length) :
    boardWeight c cs t (act cs.length sx sy swap p) = boardWeight c cs t p := by
  cases swap <;> simp [act,boardWeight,classAt_reflect_bool cs pal sx p.1 hx,
    classAt_reflect_bool cs pal sy p.2 hy,weight_symm]
theorem row_inBoard (n h len y : Nat) (hb : h+len≤n) (hy : y<n)
    (p : Cell) (hp : p∈row h len y) : p.1<n ∧ p.2<n := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  have H := List.mem_range'_1.mp hx
  simp;omega
theorem canon_inBoard (n d h y : Nat) (hd : 2*d≤n) (hh : h≤d) (hy : y+1<n)
    (p : Cell) (hp : p∈canon n d h y) : p.1<n ∧ p.2<n := by
  rcases List.mem_append.mp hp with hP|hP
  · exact row_inBoard n h (n-d) y (by omega) (by omega) p hP
  · exact row_inBoard n h d (y+1) (by omega) hy p hP
def legal (n d : Nat) (tile : List Cell) : Prop :=
  ∃ (h y : Nat) (sx sy swap : Bool), h≤d ∧ y+1<n ∧
    tile.Perm ((canon n d h y).map (act n sx sy swap))
theorem legal_nonpos (c : Certificate) (cs : List Nat) (t d : Nat) (pal : cs.reverse=cs)
    (hd : 2*d≤cs.length)
    (canonBound : ∀ h y, h≤d → y+1<cs.length →
      wt (boardWeight c cs t) (canon cs.length d h y) ≤ 0)
    (tile : List Cell) (H : legal cs.length d tile) :
    wt (boardWeight c cs t) tile ≤ 0 := by
  obtain ⟨h,y,sx,sy,sw,hh,hy,perm⟩ := H
  rw [wt_perm _ perm]
  have eq : wt (boardWeight c cs t) ((canon cs.length d h y).map (act cs.length sx sy sw)) =
      wt (boardWeight c cs t) (canon cs.length d h y) := by
    unfold wt
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    have b := canon_inBoard cs.length d h y hd hh hy p hp
    exact weight_act c cs t pal sx sy sw p b.1 b.2
  rw [eq]
  exact canonBound h y hh hy
theorem board_pos2 (t : Nat) : 0 < wt (boardWeight cert2 (classes 3 t) t) (square (classes 3 t).length) := by
  rw [boardWeight_sum,board_class_eval cert2 _ t (classes3_sum t)]
  exact (certified2 t (by omega)).1
theorem board_pos3 (t : Nat) : 0 < wt (boardWeight cert3 (classes 5 t) t) (square (classes 5 t).length) := by
  rw [boardWeight_sum,board_class_eval cert3 _ t (classes5_sum t)]
  exact (certified3 t (by omega)).1
/-- Every scaled exact cover by copies of the (n-2,2) endpoint tile is impossible
    for n = 9 + 2t, arbitrary rotations/reflections. D=1 is ordinary tiling. -/
theorem no_endpoint2 (t D : Nat) (hD : 0<D) (tiles : List (List Cell))
    (partition : tiles.flatten.Perm ((List.replicate D (square (9+2*t))).flatten))
    (copies : ∀ tile∈tiles, legal (9+2*t) 2 tile) : False := by
  have hn : (classes 3 t).length=9+2*t := by rw [classes_len];omega
  rw [←hn] at partition copies
  apply scaled_weighted_contradiction (boardWeight cert2 (classes 3 t) t) _ tiles D hD partition (board_pos2 t)
  intro tile htile
  exact legal_nonpos cert2 (classes 3 t) t 2 (classes_palindrome 3 t) (by rw [hn];omega)
    (canon_nonpos2 t) tile (copies tile htile)
/-- Every scaled exact cover by copies of the (n-3,3) endpoint tile is impossible
    for n = 13 + 2t, arbitrary rotations/reflections. D=1 is ordinary tiling. -/
theorem no_endpoint3 (t D : Nat) (hD : 0<D) (tiles : List (List Cell))
    (partition : tiles.flatten.Perm ((List.replicate D (square (13+2*t))).flatten))
    (copies : ∀ tile∈tiles, legal (13+2*t) 3 tile) : False := by
  have hn : (classes 5 t).length=13+2*t := by rw [classes_len];omega
  rw [←hn] at partition copies
  apply scaled_weighted_contradiction (boardWeight cert3 (classes 5 t) t) _ tiles D hD partition (board_pos3 t)
  intro tile htile
  exact legal_nonpos cert3 (classes 5 t) t 3 (classes_palindrome 5 t) (by rw [hn];omega)
    (canon_nonpos3 t) tile (copies tile htile)
end Endpoint
#print axioms Endpoint.no_endpoint2
#print axioms Endpoint.no_endpoint3
#check Endpoint.no_endpoint2
#check Endpoint.no_endpoint3
