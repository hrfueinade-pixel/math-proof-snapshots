import AxisForce
import LongWidth
namespace RowParity

structure FullPlacement where
  swap : Bool
  axis : AxisPlacement

def FullPlacement.act (p : FullPlacement) (c : ICell) : ICell :=
  p.axis.act (if p.swap then (c.2,c.1) else c)

def FullPlacement.offset (p : FullPlacement) (n d : Nat) : Nat :=
  (if p.axis.flipX then p.axis.tx-(n-d-1:Nat) else p.axis.tx).toNat

theorem iwalk_columns (l : List ICell) (a b : ICell) (w : IWalk l a b)
    (x : Int) (ha : a.1≤x) (hb : x≤b.1) : ∃ y, (x,y)∈l := by
  induction w with
  | nil a hm =>
    have he : a.1=x := by omega
    exact ⟨a.2,by simpa [←he] using hm⟩
  | @cons a b c ham hbm adj w ih =>
    by_cases hbx : b.1≤x
    · exact ih hbx hb
    · rcases adj with ⟨he,_⟩ | ⟨hey,hx⟩
      · omega
      · have hax : a.1=x := by omega
        exact ⟨a.2,by simpa [←hax] using ham⟩

theorem profile_span (proto : List ICell) (conn : IConnected proto) (n d : Nat)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat)) :
    ∀ x<n-d, 0<AxisForce.hits (AxisForce.eqAt x) (proto.map (fun c=>c.1.toNat)) := by
  intro x hx
  obtain ⟨y,hy⟩ := iwalk_columns proto u v (conn u hu v hv) (x:Int) (by omega) (by omega)
  have hm : x∈proto.map (fun c=>c.1.toNat) := List.mem_map.mpr ⟨(x,y),hy,by simp⟩
  have hpos : ∀ (l : List Nat), x∈l → 0<AxisForce.hits (AxisForce.eqAt x) l := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl|hm
      · simp [AxisForce.hits,AxisForce.eqAt]; omega
      · have hp := ih hm
        simp only [AxisForce.hits]
        omega
  exact hpos _ hm

theorem horizontal_profile (proto : List ICell) (n d : Nat)
    (bound : ∀ c∈proto, 0≤c.1 ∧ c.1<(n-d:Nat))
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-d-1:Nat))
    (cells : List Cell) (p : FullPlacement) (horizontal : p.swap=false)
    (copies : (cells.map asInt).Perm (proto.map p.act)) :
    (cells.map Prod.fst).Perm
      ((proto.map (fun c=>c.1.toNat)).map (AxisForce.shiftX (n-d) (p.offset n d) p.axis.flipX)) := by
  have hoff : 0≤ (if p.axis.flipX then p.axis.tx-(n-d-1:Nat) else p.axis.tx) := by
    cases hf : p.axis.flipX
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp (copies.mem_iff.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩))
      have he' := congrArg Prod.fst he
      simp [asInt,FullPlacement.act,AxisPlacement.act,horizontal,hf,left] at he'
      simp [hf]
      omega
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp (copies.mem_iff.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩))
      have he' := congrArg Prod.fst he
      simp [asInt,FullPlacement.act,AxisPlacement.act,horizontal,hf,right] at he'
      simp [hf]
      omega
  have hp := copies.map (fun c=>c.1.toNat)
  simp [List.map_map,Function.comp_def,asInt] at hp
  rw [List.map_map]
  have he : proto.map (fun c => (p.act c).1.toNat) =
      proto.map (fun c => AxisForce.shiftX (n-d) (p.offset n d) p.axis.flipX c.1.toNat) := by
    apply List.map_congr_left
    intro c hc
    have hb := bound c hc
    unfold FullPlacement.offset FullPlacement.act AxisPlacement.act AxisForce.shiftX
    cases hf : p.axis.flipX <;> simp [hf,horizontal] at *
    · omega
    · omega
  change (cells.map Prod.fst).Perm (proto.map (fun c => AxisForce.shiftX (n-d) (p.offset n d) p.axis.flipX c.1.toNat))
  rw [←he]
  exact hp

theorem vertical_width (proto : List ICell) (d : Nat)
    (spread : ∀ a∈proto, ∀ b∈proto, a.2≤b.2+(d:Int))
    (cells : List Cell) (p : FullPlacement) (vertical : p.swap=true)
    (copies : (cells.map asInt).Perm (proto.map p.act)) :
    ∀ c∈cells, ∀ e∈cells, c.1≤e.1+d := by
  intro c hc e he
  obtain ⟨a,ha,h1⟩ := List.mem_map.mp
    (copies.mem_iff.mp (List.mem_map.mpr ⟨c,hc,rfl⟩))
  obtain ⟨b,hb,h2⟩ := List.mem_map.mp
    (copies.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩))
  have h1' := congrArg Prod.fst h1
  have h2' := congrArg Prod.fst h2
  have h3 := spread a ha b hb
  have h4 := spread b hb a ha
  cases hf : p.axis.flipX <;>
    simp [FullPlacement.act,AxisPlacement.act,asInt,vertical,hf] at h1' h2' <;> omega

theorem no_mixed_long_width_near_edge (n d : Nat) (odd : n%2=1)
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
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act))
    (near : ∀ t∈tiles, (place t).swap=true →
       ∃ e∈cells t, e.1<d ∨ n-d≤e.1) : False := by
  let orient := fun t => !(place t).swap
  have hspan := profile_span proto conn n d u v hu hv left right
  have hall := AxisForce.force_horizontal_near_edge n d long
    (proto.map (fun c=>c.1.toNat)) (by simp [size])
    (by intro y hy; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy; have hb := bound c hc; omega)
    hspan tiles cells orient (fun t=>(place t).offset n d) (fun t=>(place t).axis.flipX)
    len (by exact partition)
    (by
      intro t ht ho
      exact horizontal_profile proto n d bound u v hu hv left right (cells t) (place t) (by simpa [orient] using ho) (copies t ht))
    (by
      intro t ht ho
      exact vertical_width proto d spread (cells t) (place t) (by simpa [orient] using ho) (copies t ht))
    (by intro t ht ho; exact near t ht (by simpa [orient] using ho))
  apply no_axis_long_width n d odd (by omega) proto size conn a b ha hb nonflat u v hu hv
    (by omega) tiles cells (fun t => (place t).axis) len partition
  intro t ht
  have he : (place t).swap=false := by simpa [orient] using hall t ht
  have heq : (place t).act=(place t).axis.act := by
    funext c
    simp [FullPlacement.act,he]
  simpa [heq] using copies t ht


def swapCell (c : Cell) : Cell := (c.2,c.1)
def swapI (c : ICell) : ICell := (c.2,c.1)

theorem rectangle_count (xs ys : List Nat) (a b : Nat) :
    (xs.flatMap fun x => ys.map fun y => (x,y)).countP
      (fun c => decide (c.1=a) && decide (c.2=b)) =
      xs.countP (fun x => decide (x=a)) * ys.countP (fun y => decide (y=b)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.countP_append,List.countP_map,ih,List.countP_cons]
    by_cases he : x=a <;> simp [he,Nat.add_mul,Nat.mul_comm,Nat.add_comm,Function.comp_def]

theorem square_swap_perm (n : Nat) : ((square n).map swapCell).Perm (square n) := by
  classical
  apply List.perm_iff_count.mpr
  intro c
  change (((square n).map swapCell).countP (fun x => decide (x=c))) =
    ((square n).countP (fun x => decide (x=c)))
  rw [List.countP_map]
  simp only [Function.comp_def]
  have he : (fun x : Cell => decide (swapCell x = c)) =
      (fun x => decide (x.1=c.2) && decide (x.2=c.1)) := by
    funext x
    rcases x with ⟨x,y⟩
    rcases c with ⟨a,b⟩
    simp [swapCell,Bool.and_comm]
  have he' : (fun x : Cell => decide (x=c)) =
      (fun x => decide (x.1=c.1) && decide (x.2=c.2)) := by
    funext x
    rcases x with ⟨x,y⟩
    rcases c with ⟨a,b⟩
    simp
  rw [he,he']
  unfold square
  rw [rectangle_count,rectangle_count,Nat.mul_comm]

def FullPlacement.rotate (p : FullPlacement) : FullPlacement :=
    ⟨!p.swap,⟨p.axis.flipY,p.axis.flipX,p.axis.ty,p.axis.tx⟩⟩

theorem rotate_act (p : FullPlacement) (c : ICell) :
    p.rotate.act c = swapI (p.act c) := by
  unfold FullPlacement.rotate FullPlacement.act swapI AxisPlacement.act AxisPlacement.row
  cases h : p.swap <;> simp [h]

theorem no_mixed_long_width_either_edge (n d : Nat) (odd : n%2=1)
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
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act))
    (near : (∀ t∈tiles, (place t).swap=true →
       ∃ e∈cells t, e.1<d ∨ n-d≤e.1) ∨
      (∀ t∈tiles, (place t).swap=false →
       ∃ e∈cells t, e.2<d ∨ n-d≤e.2)) : False := by
  rcases near with hn|hn
  · exact no_mixed_long_width_near_edge n d odd long proto size conn a b ha hb nonflat
      u v hu hv left right bound spread tiles cells place len partition copies hn
  · let cells' := fun t => (cells t).map swapCell
    let place' := fun t => (place t).rotate
    have hp := (partition.map swapCell).trans (square_swap_perm n)
    have hp' : (tiles.flatMap cells').Perm (square n) := by
      simpa [List.map_flatMap,cells'] using hp
    have hc' : ∀ t∈tiles, ((cells' t).map asInt).Perm (proto.map (place' t).act) := by
      intro t ht
      have hc := (copies t ht).map swapI
      simp only [List.map_map] at hc ⊢
      have he : swapI ∘ asInt = asInt ∘ swapCell := by
        funext c
        rfl
      have hf : swapI ∘ (place t).act = (place' t).act := by
        funext c
        exact (rotate_act (place t) c).symm
      rw [he,hf] at hc
      simpa [cells',List.map_map] using hc
    have hn' : ∀ t∈tiles, (place' t).swap=true → ∃ e∈cells' t,e.1<d ∨ n-d≤e.1 := by
      intro t ht hs
      have hs' : (place t).swap=false := by simpa [place',FullPlacement.rotate] using hs
      obtain ⟨e,he,hside⟩ := hn t ht hs'
      exact ⟨swapCell e,List.mem_map.mpr ⟨e,he,rfl⟩,hside⟩
    exact no_mixed_long_width_near_edge n d odd long proto size conn a b ha hb nonflat
      u v hu hv left right bound spread tiles cells' place' len hp' hc' hn'

#print axioms no_mixed_long_width_near_edge
#print axioms no_mixed_long_width_either_edge
end RowParity
