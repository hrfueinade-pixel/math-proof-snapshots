import RowParity
namespace RowParity
def Adj (a b : Cell) : Prop :=
  (a.1=b.1 ∧ (a.2+1=b.2 ∨ b.2+1=a.2)) ∨
  (a.2=b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1))
inductive Walk (l : List Cell) : Cell → Cell → Prop
| nil (a) : a ∈ l → Walk l a a
| cons {a b c} : a∈l → b∈l → Adj a b → Walk l b c → Walk l a c

def Connected (l : List Cell) := ∀ a∈l, ∀ b∈l, Walk l a b

theorem walk_cross (l : List Cell) (a b : Cell) (w : Walk l a b)
    (x : Nat) (ha : a.1≤x) (hb : x<b.1) :
    ∃ y, (x,y)∈l ∧ (x+1,y)∈l := by
  induction w with
  | nil a hm => omega
  | @cons a b c ham hbm adj w ih =>
    by_cases hbx : b.1≤x
    · exact ih hbx hb
    · have hey : a.2=b.2 := by unfold Adj at adj; omega
      have hax : a.1=x := by unfold Adj at adj; omega
      have hbb : b.1=x+1 := by unfold Adj at adj; omega
      exact ⟨a.2, by simpa [←hax] using ham, by simpa [←hbb,hey] using hbm⟩

theorem walk_end_mem {l : List Cell} {a b : Cell} (w : Walk l a b) : b∈l := by
  induction w with
  | nil a hm => exact hm
  | cons ha hb adj w ih => exact ih

theorem walk_columns (l : List Cell) (a b : Cell) (w : Walk l a b)
    (x : Nat) (ha : a.1≤x) (hb : x≤b.1) : ∃ y, (x,y)∈l := by
  by_cases he : x=b.1
  · have hm : b ∈ l := walk_end_mem w
    exact ⟨b.2, by simpa [he] using hm⟩
  · exact (walk_cross l a b w x ha (by omega)).imp (fun _ h => h.1)

theorem column_single_length (n x : Nat) (hx : x<n)
    (tiles : List τ) (cells : τ → List Cell) (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (cross : ∀ t ∈ tiles, ∃ y, (x,y) ∈ cells t) :
    ∀ t∈tiles, ((cells t).filter (col x)).length=1 := by
  let f := fun t => (cells t).filter (col x)
  have hp := partition.filter (col x)
  rw [List.filter_flatMap,square_col n x hx] at hp
  have hlen := hp.length_eq
  simp only [List.length_map,List.length_range] at hlen
  have hpos : ∀ t ∈ tiles, 0<(f t).length := by
    intro t ht
    obtain ⟨y,hy⟩ := cross t ht
    have hm : (x,y) ∈ f t := List.mem_filter.mpr ⟨hy,by simp [col]⟩
    cases h : f t with
    | nil => simp [h] at hm
    | cons a l => simp
  have he : (tiles.flatMap f).length=tiles.length := by simpa [f,len] using hlen
  exact flatMap_single_length tiles f hpos he

theorem same_col_unique (l : List Cell) (x y z : Nat)
    (h : (l.filter (col x)).length=1) (hy : (x,y)∈l) (hz : (x,z)∈l) :
    y=z := by
  have h1 := list_length_one_of_mem (l.filter (col x)) (x,y) h
    (List.mem_filter.mpr ⟨hy, by simp [col]⟩)
  have h2 := list_length_one_of_mem (l.filter (col x)) (x,z) h
    (List.mem_filter.mpr ⟨hz, by simp [col]⟩)
  rw [h1] at h2
  simpa using h2

theorem run_from_cross (l : List Cell) (s k : Nat) (r : Nat)
    (hr : (s,r) ∈ l)
    (one : ∀ x, s≤x → x≤s+k → (l.filter (col x)).length=1)
    (edge : ∀ x, s≤x → x<s+k → ∃ y, (x,y)∈l ∧ (x+1,y)∈l) :
    ∀ j≤k, (s+j,r)∈l := by
  intro j hj
  induction j with
  | zero => simpa using hr
  | succ j ih =>
    have hj' : j≤k := by omega
    have hprev := ih hj'
    obtain ⟨y,hy,hyn⟩ := edge (s+j) (by omega) (by omega)
    have h := same_col_unique l (s+j) r y (one (s+j) (by omega) (by omega)) hprev hy
    rw [←h] at hyn
    simpa [Nat.add_assoc] using hyn

theorem hits_filter_length (p : α → Bool) (l : List α) :
    hits p l=(l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [hits,h,ih,Nat.add_comm]

theorem run_length (l : List Cell) (s k r : Nat)
    (run : ∀ j<k, (s+j,r)∈l) : k≤l.length := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    have hm := run k (by omega)
    have hend := List.length_erase_of_mem hm
    have hr : ∀ j<k, (s+j,r)∈l.erase (s+k,r) := by
      intro j hj
      have hne : (s+j,r) ≠ (s+k,r) := by
        intro h
        have hh := congrArg Prod.fst h
        simp at hh
        omega
      exact (List.mem_erase_of_ne hne).mpr (run j (by omega))
    have hb := ih (l.erase (s+k,r)) hr
    have hp : 0<l.length := by
      cases l with
      | nil => simp at hm
      | cons a tl => simp
    omega

theorem hits_run (l : List Cell) (s k r : Nat)
    (run : ∀ j<k, (s+j,r)∈l) :
    k≤hits (fun c => decide (c.2=r)) l := by
  rw [hits_filter_length]
  exact run_length _ s k r (fun j hj => List.mem_filter.mpr ⟨run j hj,by simp⟩)

theorem connected_common_interval (n s k : Nat) (hrange : s+k<n)
    (tiles : List τ) (cells : τ → List Cell) (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (conn : ∀ t∈tiles, Connected (cells t))
    (ext : ∀ t∈tiles, ∃ a∈cells t, ∃ b∈cells t, a.1≤s ∧ s+k≤b.1) :
    ∀ t∈tiles, ∃ r, ∀ j≤k, (s+j,r)∈cells t := by
  have cross : ∀ x, s≤x → x≤s+k → ∀ t∈tiles, ∃ y, (x,y)∈cells t := by
    intro x hxs hxk t ht
    obtain ⟨a,ha,b,hb,al,br⟩ := ext t ht
    exact walk_columns _ _ _ (conn t ht a ha b hb) x (by omega) (by omega)
  intro t ht
  obtain ⟨r,hr⟩ := cross s (by omega) (by omega) t ht
  refine ⟨r,run_from_cross _ s k r hr ?_ ?_⟩
  · intro x hxs hxk
    exact column_single_length n x (by omega) tiles cells len partition (cross x hxs hxk) t ht
  · intro x hxs hxk
    obtain ⟨a,ha,b,hb,al,br⟩ := ext t ht
    exact walk_cross _ _ _ (conn t ht a ha b hb) x (by omega) (by omega)

def AxisPlacement.invRow (p : AxisPlacement) (y : Int) : Int :=
    if p.flipY then p.ty-y else y-p.ty
theorem inverseRow (p : AxisPlacement) (y : Int) :
    p.row (p.invRow y) = y := by
  unfold AxisPlacement.invRow AxisPlacement.row
  cases h : p.flipY <;> simp [h] <;> omega

theorem no_axis_large_row_tiling_auto_reference (n x : Nat) (odd : n%2=1) (hx : x<n)
    (proto : List ICell) (size : proto.length=n)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (adj : b.2=a.2+1)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (spans : ∀ t ∈ tiles, (x,ref t) ∈ cells t)
    (larges : ∀ t ∈ tiles, n<2*hits (rowHit (ref t : Int)) ((cells t).map asInt))
    (copies : ∀ t ∈ tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  cases ht : tiles with
  | nil =>
    simp [ht] at len
    omega
  | cons t ts =>
    have hmem : t∈tiles := by simp [ht]
    let r := (place t).invRow (ref t : Int)
    have hr : (place t).row r = (ref t : Int) := inverseRow _ _
    have hp := hits_perm (rowHit ((place t).row r)) (copies t hmem)
    conv at hp => rhs; rw [hits_map]
    have he : (fun a => rowHit ((place t).row r) ((place t).act a)) = rowHit r := by
      funext a
      exact rowHit_transport _ _ _
    rw [he,hr] at hp
    have hlarge := larges t hmem
    rw [hp] at hlarge
    exact no_axis_large_row_tiling n x odd hx proto r size hlarge
      a b ha hb adj tiles cells ref place len partition spans larges copies

theorem no_axis_connected_common_interval (n s k : Nat) (odd : n%2=1)
    (hrange : s+k<n) (long : n<2*(k+1))
    (proto : List ICell) (size : proto.length=n)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (adj : b.2=a.2+1)
    (tiles : List τ) (cells : τ → List Cell) (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (conn : ∀ t∈tiles, Connected (cells t))
    (ext : ∀ t∈tiles, ∃ a∈cells t, ∃ b∈cells t, a.1≤s ∧ s+k≤b.1)
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  classical
  have h := connected_common_interval n s k hrange tiles cells len partition conn ext
  let ref : τ→Nat := fun t => if ht : t∈tiles then Classical.choose (h t ht) else 0
  have run : ∀ t∈tiles, ∀ j≤k, (s+j,ref t)∈cells t := by
    intro t ht
    simpa [ref,ht] using Classical.choose_spec (h t ht)
  apply no_axis_large_row_tiling_auto_reference n s odd (by omega) proto size a b ha hb adj
      tiles cells ref place len partition
  · intro t ht
    simpa using run t ht 0 (by omega)
  · intro t ht
    have hn := hits_run (cells t) s (k+1) (ref t) (fun j hj => run t ht j (by omega))
    rw [hits_map]
    have he : (fun a => rowHit (ref t : Int) (asInt a)) = (fun c : Cell => decide (c.2=ref t)) := by
      funext c
      simp [rowHit,asInt]; omega
    rw [he]
    omega
  · exact copies


theorem tile_in_board (n : Nat) (tiles : List τ) (cells : τ → List Cell)
    (partition : (tiles.flatMap cells).Perm (square n))
    (t : τ) (ht : t∈tiles) (p : Cell) (hp : p∈cells t) : p.1<n ∧ p.2<n := by
  have hm : p ∈ tiles.flatMap cells := List.mem_flatMap.mpr ⟨t,ht,hp⟩
  have hs := partition.mem_iff.mp hm
  unfold square at hs
  obtain ⟨x,hx,hp'⟩ := List.mem_flatMap.mp hs
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp'
  exact ⟨List.mem_range.mp hx,List.mem_range.mp hy⟩

theorem long_width_extrema (n d : Nat)
    (tiles : List τ) (cells : τ → List Cell) (place : τ→AxisPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (proto : List ICell) (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (width : u.1+(n:Int)-(d:Int)-1≤v.1)
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    ∀ t∈tiles, ∃ a∈cells t, ∃ b∈cells t, a.1≤d ∧ n-d-1≤b.1 := by
  intro t ht
  have hu' : (place t).act u ∈ proto.map (place t).act := List.mem_map.mpr ⟨u,hu,rfl⟩
  have hv' : (place t).act v ∈ proto.map (place t).act := List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨a,ha,hea⟩ := List.mem_map.mp ((copies t ht).mem_iff.mpr hu')
  obtain ⟨b,hb,heb⟩ := List.mem_map.mp ((copies t ht).mem_iff.mpr hv')
  have hab := (tile_in_board n tiles cells partition t ht a ha).1
  have hbb := (tile_in_board n tiles cells partition t ht b hb).1
  have h1 := congrArg Prod.fst hea
  have h2 := congrArg Prod.fst heb
  cases h : (place t).flipX
  · simp [asInt,AxisPlacement.act,h] at h1 h2
    exact ⟨a,ha,b,hb,by omega,by omega⟩
  · simp [asInt,AxisPlacement.act,h] at h1 h2
    exact ⟨b,hb,a,ha,by omega,by omega⟩

/-- An odd square cannot be tiled by axis-preserving copies of a connected
n-cell prototype with longitudinal span ≥ n-d and cells in consecutive
rows, if n > 4d. Connectivity is requested for every copy. The unique
reference row and common run are derived, not assumed. -/
theorem no_axis_connected_long_width (n d : Nat) (odd : n%2=1)
    (long : 4*d<n)
    (proto : List ICell) (size : proto.length=n)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (adj : b.2=a.2+1)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (width : u.1+(n:Int)-(d:Int)-1≤v.1)
    (tiles : List τ) (cells : τ → List Cell) (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (conn : ∀ t∈tiles, Connected (cells t))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  apply no_axis_connected_common_interval n d (n-2*d-1) odd (by omega) (by omega)
    proto size a b ha hb adj tiles cells place len partition conn
  · intro t ht
    obtain ⟨a,ha,b,hb,h1,h2⟩ :=
      long_width_extrema n d tiles cells place partition proto u v hu hv width copies t ht
    exact ⟨a,ha,b,hb,h1,by omega⟩
  · exact copies


def IAdj (a b : ICell) : Prop :=
  (a.1=b.1 ∧ (a.2+1=b.2 ∨ b.2+1=a.2)) ∨
  (a.2=b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1))
inductive IWalk (l : List ICell) : ICell → ICell → Prop
| nil (a) : a ∈ l → IWalk l a a
| cons {a b c} : a∈l → b∈l → IAdj a b → IWalk l b c → IWalk l a c
def IConnected (l : List ICell) := ∀ a∈l, ∀ b∈l, IWalk l a b

theorem iwalk_vertical (l : List ICell) (a b : ICell) (w : IWalk l a b)
    (different : a.2≠b.2) : ∃ u∈l, ∃ v∈l, v.2=u.2+1 := by
  induction w with
  | nil a hm => exact False.elim (different rfl)
  | @cons a b c ha hb adj w ih =>
    by_cases h : a.2=b.2
    · exact ih (by omega)
    · rcases adj with ⟨_,hv⟩ | ⟨he,_⟩
      · rcases hv with hv | hv
        · exact ⟨a,ha,b,hb,hv.symm⟩
        · exact ⟨b,hb,a,ha,hv.symm⟩
      · exact False.elim (h he)

def toCell (c : ICell) : Cell := (c.1.toNat,c.2.toNat)

theorem toCell_asInt (c : Cell) : toCell (asInt c)=c := by
  rcases c with ⟨x,y⟩
  simp [toCell,asInt]

theorem act_iAdj (p : AxisPlacement) (a b : ICell) (adj : IAdj a b) :
    IAdj (p.act a) (p.act b) := by
  unfold IAdj at adj ⊢
  unfold AxisPlacement.act AxisPlacement.row
  cases hx : p.flipX <;> cases hy : p.flipY <;> simp [hx,hy] <;> omega

theorem asInt_adj (a b : Cell) (h : IAdj (asInt a) (asInt b)) : Adj a b := by
  unfold IAdj asInt at h
  unfold Adj
  simp at h
  omega

theorem actual_cell_mem (proto : List ICell) (cells : List Cell) (p : AxisPlacement)
    (copies : (cells.map asInt).Perm (proto.map p.act)) (u : ICell) (hu : u∈proto) :
    toCell (p.act u)∈cells := by
  have hm : p.act u ∈ proto.map p.act := List.mem_map.mpr ⟨u,hu,rfl⟩
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (copies.mem_iff.mpr hm)
  rw [←he,toCell_asInt]
  exact ha

theorem actual_cell_int (proto : List ICell) (cells : List Cell) (p : AxisPlacement)
    (copies : (cells.map asInt).Perm (proto.map p.act)) (u : ICell) (hu : u∈proto) :
    asInt (toCell (p.act u))=p.act u := by
  have hm : p.act u ∈ proto.map p.act := List.mem_map.mpr ⟨u,hu,rfl⟩
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (copies.mem_iff.mpr hm)
  rw [←he,toCell_asInt]

theorem iwalk_transport (proto : List ICell) (cells : List Cell) (p : AxisPlacement)
    (copies : (cells.map asInt).Perm (proto.map p.act)) (u v : ICell)
    (w : IWalk proto u v) :
    Walk cells (toCell (p.act u)) (toCell (p.act v)) := by
  induction w with
  | nil a ha => exact Walk.nil _ (actual_cell_mem proto cells p copies a ha)
  | @cons a b c ha hb adj w ih =>
    apply Walk.cons (actual_cell_mem proto cells p copies a ha)
        (actual_cell_mem proto cells p copies b hb) _ ih
    apply asInt_adj
    rw [actual_cell_int proto cells p copies a ha,actual_cell_int proto cells p copies b hb]
    exact act_iAdj p a b adj

theorem connected_transport (proto : List ICell) (cells : List Cell) (p : AxisPlacement)
    (copies : (cells.map asInt).Perm (proto.map p.act))
    (conn : IConnected proto) : Connected cells := by
  intro a ha b hb
  have ha' : asInt a ∈ cells.map asInt := List.mem_map.mpr ⟨a,ha,rfl⟩
  have hb' : asInt b ∈ cells.map asInt := List.mem_map.mpr ⟨b,hb,rfl⟩
  obtain ⟨u,hu,he⟩ := List.mem_map.mp (copies.mem_iff.mp ha')
  obtain ⟨v,hv,hf⟩ := List.mem_map.mp (copies.mem_iff.mp hb')
  have w := iwalk_transport proto cells p copies u v (conn u hu v hv)
  rw [he,hf,toCell_asInt,toCell_asInt] at w
  exact w

/-- All-axis-preserving portion of the long-width tiling exclusion.
Only the prototype is assumed connected, nonflat, large in x.
Connectedness of copies and vertical edge are both derived. -/
theorem no_axis_long_width (n d : Nat) (odd : n%2=1)
    (long : 4*d<n)
    (proto : List ICell) (size : proto.length=n)
    (conn : IConnected proto)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (nonflat : a.2≠b.2)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (width : u.1+(n:Int)-(d:Int)-1≤v.1)
    (tiles : List τ) (cells : τ → List Cell) (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  obtain ⟨a',ha',b',hb',adj⟩ := iwalk_vertical proto a b (conn a ha b hb) nonflat
  exact no_axis_connected_long_width n d odd long proto size a' b' ha' hb' adj
    u v hu hv width tiles cells place len partition
    (fun t ht => connected_transport proto (cells t) (place t) (copies t ht) conn) copies

#print axioms no_axis_connected_common_interval
#print axioms no_axis_connected_long_width
#print axioms no_axis_long_width
end RowParity
