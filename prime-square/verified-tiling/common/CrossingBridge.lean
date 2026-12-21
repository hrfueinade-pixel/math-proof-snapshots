import MixedBridge
import GridCrossing
import WidthSpread
namespace RowParity

theorem swapI_adj (a b : ICell) (h : IAdj a b) : IAdj (swapI a) (swapI b) := by
  unfold IAdj swapI at *
  simp at *
  omega

theorem swapI_walk (l : List ICell) (a b : ICell) (w : IWalk l a b) :
    IWalk (l.map swapI) (swapI a) (swapI b) := by
  induction w with
  | nil a ha => exact IWalk.nil _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  | @cons a b c ha hb adj w ih =>
    exact IWalk.cons (List.mem_map.mpr ⟨a,ha,rfl⟩) (List.mem_map.mpr ⟨b,hb,rfl⟩) (swapI_adj a b adj) ih

theorem swapI_connected (proto : List ICell) (conn : IConnected proto) :
    IConnected (proto.map swapI) := by
  intro a ha b hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  exact swapI_walk proto u v (conn u hu v hv)

theorem full_connected (proto : List ICell) (l : List Cell) (p : FullPlacement)
    (conn : IConnected proto) (copies : (l.map asInt).Perm (proto.map p.act)) :
    Connected l := by
  cases hs : p.swap
  · apply connected_transport proto l p.axis _ conn
    have he : p.act=p.axis.act := by funext c; simp [FullPlacement.act,hs]
    simpa [he] using copies
  · apply connected_transport (proto.map swapI) l p.axis _ (swapI_connected proto conn)
    have he : p.act=p.axis.act ∘ swapI := by funext c; simp [FullPlacement.act,hs,swapI]
    simpa [List.map_map,he] using copies

theorem walk_as_grid (l : List Cell) {a b : Cell} (w : Walk l a b) :
    ∃ path, GridCrossing.Walk (asInt a) path (asInt b) ∧
      ∀ c∈asInt a::path, c∈l.map asInt := by
  induction w with
  | nil a ha =>
    refine ⟨[],GridCrossing.Walk.nil _,?_⟩
    intro c hc
    simp at hc
    subst c
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  | @cons a b c ha hb adj w ih =>
    obtain ⟨path,hp,hm⟩ := ih
    have had : GridCrossing.Adj (asInt a) (asInt b) := by
      unfold GridCrossing.Adj asInt Adj at *
      simp at *
      omega
    refine ⟨asInt b::path,GridCrossing.Walk.cons had hp,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with he|he
    · subst x
      exact List.mem_map.mpr ⟨a,ha,rfl⟩
    · exact hm x he

theorem full_extrema (n d : Nat)
    (proto : List ICell) (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (width : u.1+(n:Int)-(d:Int)-1≤v.1)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act))
    (t : τ) (ht : t∈tiles) :
    ∃ a∈cells t, ∃ b∈cells t,
      (if (place t).swap then a.2≤d ∧ n-d-1≤b.2 else a.1≤d ∧ n-d-1≤b.1) := by
  have hu' : (place t).act u ∈ proto.map (place t).act := List.mem_map.mpr ⟨u,hu,rfl⟩
  have hv' : (place t).act v ∈ proto.map (place t).act := List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨a,ha,hea⟩ := List.mem_map.mp ((copies t ht).mem_iff.mpr hu')
  obtain ⟨b,hb,heb⟩ := List.mem_map.mp ((copies t ht).mem_iff.mpr hv')
  have hab := tile_in_board n tiles cells partition t ht a ha
  have hbb := tile_in_board n tiles cells partition t ht b hb
  cases hs : (place t).swap
  · have h1 := congrArg Prod.fst hea
    have h2 := congrArg Prod.fst heb
    cases hf : (place t).axis.flipX
    · simp [asInt,FullPlacement.act,AxisPlacement.act,hs,hf] at h1 h2
      exact ⟨a,ha,b,hb,by simp [hs]; omega⟩
    · simp [asInt,FullPlacement.act,AxisPlacement.act,hs,hf] at h1 h2
      exact ⟨b,hb,a,ha,by simp [hs]; omega⟩
  · have h1 := congrArg Prod.snd hea
    have h2 := congrArg Prod.snd heb
    cases hf : (place t).axis.flipY
    · simp [asInt,FullPlacement.act,AxisPlacement.act,AxisPlacement.row,hs,hf] at h1 h2
      exact ⟨a,ha,b,hb,by simp [hs]; omega⟩
    · simp [asInt,FullPlacement.act,AxisPlacement.act,AxisPlacement.row,hs,hf] at h1 h2
      exact ⟨b,hb,a,ha,by simp [hs]; omega⟩

theorem square_hits_cell_le_one (n : Nat) (c : Cell) :
    hits (fun p => decide (p=c)) (square n)≤1 := by
  have h : (fun p : Cell => decide (p=c)) =
     (fun p => decide (p.1=c.1) && decide (p.2=c.2)) := by
    funext p
    rcases p with ⟨x,y⟩
    rcases c with ⟨a,b⟩
    simp
  have he : ∀ (p : Cell→Bool) (l : List Cell), hits p l = l.countP p := by
    intro p l
    induction l with
    | nil => rfl
    | cons a l ih => simp [hits,List.countP_cons,ih,Nat.add_comm]
  rw [h,he]
  unfold square
  rw [rectangle_count,List.countP_eq_length_filter,List.countP_eq_length_filter,
      filter_range_eq,filter_range_eq]
  split <;> split <;> simp

theorem disjoint_tile_cells (n : Nat) (tiles : List τ) (cells : τ→List Cell)
    (partition : (tiles.flatMap cells).Perm (square n))
    (t u : τ) (ht : t∈tiles) (hu : u∈tiles) (hne : t≠u)
    (c : Cell) (hc : c∈cells t) (hd : c∈cells u) : False := by
  have hcount : 2≤hits (fun p=>decide (p=c)) (tiles.flatMap cells) := by
    clear partition
    induction tiles with
    | nil => simp at ht
    | cons a l ih =>
      rw [List.flatMap_cons,hits_append]
      by_cases hta : t=a
      · subst a
        have hu' : u∈l := (List.mem_cons.mp hu).resolve_left hne.symm
        have h1 := hits_pos_mem (fun p=>decide (p=c)) (cells t) c hc (by simp)
        have h2 := hits_pos_mem (fun p=>decide (p=c)) (l.flatMap cells) c
          (List.mem_flatMap.mpr ⟨u,hu',hd⟩) (by simp)
        omega
      · have ht' : t∈l := (List.mem_cons.mp ht).resolve_left hta
        by_cases hua : u=a
        · subst a
          have h1 := hits_pos_mem (fun p=>decide (p=c)) (cells u) c hd (by simp)
          have h2 := hits_pos_mem (fun p=>decide (p=c)) (l.flatMap cells) c
            (List.mem_flatMap.mpr ⟨t,ht',hc⟩) (by simp)
          omega
        · have hu' : u∈l := (List.mem_cons.mp hu).resolve_left hua
          have h := ih ht' hu'
          omega
  rw [hits_perm _ partition] at hcount
  have hh := square_hits_cell_le_one n c
  omega

theorem either_edge_from_crossing (n d : Nat) (long : 4*d<n)
    (proto : List ICell) (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (width : u.1+(n:Int)-(d:Int)-1≤v.1)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    (∀ t∈tiles, (place t).swap=true → ∃ e∈cells t, e.1<d ∨ n-d≤e.1) ∨
    (∀ t∈tiles, (place t).swap=false → ∃ e∈cells t, e.2<d ∨ n-d≤e.2) := by
  classical
  by_cases hv : ∀ t∈tiles, (place t).swap=true → ∃ e∈cells t, e.1<d ∨ n-d≤e.1
  · exact Or.inl hv
  by_cases hh : ∀ t∈tiles, (place t).swap=false → ∃ e∈cells t, e.2<d ∨ n-d≤e.2
  · exact Or.inr hh
  exfalso
  simp only [Classical.not_forall,not_imp,not_exists,not_or] at hv hh
  obtain ⟨tv,hvt,hswap,vc⟩ := hv
  obtain ⟨th,hht,hunswap,hc⟩ := hh
  obtain ⟨a,ha,b,hb,he⟩ := full_extrema n d proto u v hu hv width tiles cells place partition copies th hht
  obtain ⟨c,hc',z,hz,ve⟩ := full_extrema n d proto u v hu hv width tiles cells place partition copies tv hvt
  simp [hunswap] at he
  simp [hswap] at ve
  obtain ⟨l,hw,hl⟩ := walk_as_grid _ (full_connected proto (cells th) (place th) conn (copies th hht) a ha b hb)
  obtain ⟨r,vw,hr⟩ := walk_as_grid _ (full_connected proto (cells tv) (place tv) conn (copies tv hvt) c hc' z hz)
  apply GridCrossing.band_crossing (d:Int) (n-d-1:Nat) hw vw
  · simp [asInt]; omega
  · simp [asInt]; omega
  · intro p hp
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp (hl p hp)
    have hh : ¬(e.2<d ∨ n-d≤e.2) := fun h => hc e ⟨hem,h⟩
    simp [asInt]
    omega
  · intro p hp
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp (hr p hp)
    have hh : ¬(e.1<d ∨ n-d≤e.1) := fun h => vc e ⟨hem,h⟩
    simp [asInt]
    omega
  · intro p hp q hq heq
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp (hl p hp)
    obtain ⟨f,hfm,heq'⟩ := List.mem_map.mp (hr q hq)
    have he : f=e := by
      have h := congrArg toCell (heq'.trans heq.symm)
      simpa [toCell_asInt] using h
    subst f
    exact disjoint_tile_cells n tiles cells partition th tv hht hvt
      (by intro h; subst tv; simp [hunswap] at hswap) e hem hfm

theorem no_d4_long_width (n d : Nat) (odd : n%2=1)
    (long : 2*d*d+6*d<n)
    (proto : List ICell) (size : proto.length=n)
    (conn : IConnected proto)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (nonflat : a.2≠b.2)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat))
    (bound : ∀ c∈proto, 0≤c.1 ∧ c.1<(n-d:Nat))
    (spread : ∀ a∈proto, ∀ b∈proto, a.2≤b.2+(d:Int))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False :=
  no_mixed_long_width_either_edge n d odd long proto size conn a b ha hb nonflat
    u v hu hv left right bound spread tiles cells place len partition copies
    (either_edge_from_crossing n d (by omega) proto conn u v hu hv (by omega) tiles cells place partition copies)


/-- Fully geometric long-width exclusion. The short-axis budget and
orientation confinement both derived from prototype connectedness and exact
board coverage. Coordinates of source normalized longitudinally. -/
theorem no_d4_long_width_full (n d : Nat) (odd : n%2=1)
    (long : 2*d*d+6*d<n)
    (proto : List ICell) (size : proto.length=n)
    (conn : IConnected proto)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (nonflat : a.2≠b.2)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat))
    (bound : ∀ c∈proto, 0≤c.1 ∧ c.1<(n-d:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  apply no_d4_long_width n d odd long proto size conn a b ha hb nonflat u v hu hv left right bound ?_ tiles cells place len partition copies
  · intro x hx y hy
    have hc : ∀ j<n-d, ∃ c∈proto, c.1=(j:Int) := by
      intro j hj
      obtain ⟨r,hr⟩ := iwalk_columns proto u v (conn u hu v hv) (j:Int) (by omega) (by omega)
      exact ⟨(j,r),hr,rfl⟩
    have h := connected_spread_budget proto n (n-d) size conn hc x y hx hy
    omega


/-- A connected n-cell polyomino of exact width n−d cannot tile
the odd square when d>0 and n>2d²+6d. No nonflatness hypothesis:
it follows from n distinct cells and width < n. -/
theorem no_d4_long_polyomino (n d : Nat) (odd : n%2=1)
    (positive : 0<d) (long : 2*d*d+6*d<n)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat))
    (bound : ∀ c∈proto, 0≤c.1 ∧ c.1<(n-d:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨a,ha,b,hb,nonflat⟩ := nonflat_of_width proto n (n-d) distinct size (by omega) bound
  exact no_d4_long_width_full n d odd long proto size conn a b ha hb nonflat
    u v hu hv left right bound tiles cells place len partition copies

theorem no_d4_width_minus_two_large (n : Nat) (odd : n%2=1)
    (large : 20<n)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-3:Nat))
    (bound : ∀ c∈proto, 0≤c.1 ∧ c.1<(n-2:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False :=
  no_d4_long_polyomino n 2 odd (by decide) (by omega) proto size distinct conn
    u v hu hv left (by simpa [Nat.sub_sub] using right) bound tiles cells place len partition copies

#print axioms no_d4_long_width
#print axioms no_d4_long_width_full
#print axioms no_d4_long_polyomino
#print axioms no_d4_width_minus_two_large
end RowParity
