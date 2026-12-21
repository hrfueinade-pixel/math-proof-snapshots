import Std.Tactic
namespace RowParity
abbrev Cell := Nat × Nat
def hits (p : α → Bool) : List α → Nat
  | [] => 0
  | a::l => (if p a then 1 else 0) + hits p l

theorem hits_append (p : α → Bool) (a b : List α) :
    hits p (a ++ b) = hits p a + hits p b := by
  induction a with
  | nil => simp [hits]
  | cons x xs ih => simp [hits,ih,Nat.add_assoc]

theorem hits_map (p : β → Bool) (f : α → β) (l : List α) :
    hits p (l.map f) = hits (fun a => p (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits,ih]

theorem hits_perm (p : α → Bool) {a b : List α} (h : a.Perm b) :
    hits p a = hits p b := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [hits,ih]
  | swap x y l => simp only [hits]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem hits_complement (p : α → Bool) (l : List α) :
    hits p l + hits (fun a => !(p a)) l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [hits,h] <;> omega

def ev (x : Nat) : Bool := decide (x % 2 = 0)
def evenRow (c : Cell) : Bool := ev c.2
def oddRow (c : Cell) : Bool := !(evenRow c)
def defect (r : Nat) (c : Cell) : Bool := decide (c.2 % 2 ≠ r % 2)

theorem defect_even (r : Nat) (hr : ev r = true) (l : List Cell) :
    hits (defect r) l = hits oddRow l := by
  have h0 : r % 2 = 0 := by simpa [ev] using hr
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.2 % 2 = 0 <;> simp [hits,defect,oddRow,evenRow,ev,h,h0,ih]

theorem defect_odd (r : Nat) (hr : ev r = false) (l : List Cell) :
    hits (defect r) l = hits evenRow l := by
  have h0 : r % 2 = 1 := by
    simp [ev] at hr
    omega
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.2 % 2 = 0
    · simp [hits,defect,evenRow,ev,h,h0,ih]
    · have h1 : a.2 % 2 = 1 := by omega
      simp [hits,defect,evenRow,ev,h1,h0,ih]

theorem tile_even_hits (n q r : Nat) (l : List Cell)
    (len : l.length = n) (df : hits (defect r) l = q) :
    hits evenRow l = if ev r then n-q else q := by
  cases h : ev r
  · simpa [h,defect_odd r h l] using df
  · rw [defect_even r h l] at df
    have hc := hits_complement evenRow l
    change hits evenRow l + hits oddRow l = l.length at hc
    rw [df,len] at hc
    simp [h]
    omega

theorem range_even_odd (n : Nat) :
    hits ev (List.range n) = hits (fun a => !(ev a)) (List.range n) + n%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,hits_append,hits_append]
    by_cases h : n%2=0
    · have hnext : (n+1)%2=1 := by omega
      simp [hits,ev,h,hnext] at *
      omega
    · have h1 : n%2=1 := by omega
      have hnext : (n+1)%2=0 := by omega
      simp [hits,ev,h1,hnext] at *
      omega

def square (n : Nat) : List Cell :=
    (List.range n).flatMap fun x => (List.range n).map fun y => (x,y)

theorem rectangle_even (xs ys : List Nat) :
    hits evenRow (xs.flatMap fun x => ys.map fun y => (x,y)) =
      xs.length * hits ev ys := by
  induction xs with
  | nil => simp [hits]
  | cons a l ih =>
    simp only [List.flatMap_cons,hits_append,hits_map,ih,List.length_cons,Nat.succ_mul]
    change hits ev ys + l.length * hits ev ys =
       l.length * hits ev ys + hits ev ys
    omega

theorem square_even (n : Nat) :
    hits evenRow (square n) = n * hits ev (List.range n) := by
  unfold square
  rw [rectangle_even,List.length_range]

theorem total_even (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (n q : Nat)
    (size : ∀ t ∈ tiles, (cells t).length = n)
    (defects : ∀ t ∈ tiles, hits (defect (ref t)) (cells t) = q) :
    hits evenRow (tiles.flatMap cells) =
      hits ev (tiles.map ref)*(n-q) +
        hits (fun a => !(ev a)) (tiles.map ref)*q := by
  induction tiles with
  | nil => simp [hits]
  | cons t ts ih =>
    have ht := tile_even_hits n q (ref t) (cells t) (size t (by simp)) (defects t (by simp))
    have hs := ih (fun t ht => size t (by simp [ht])) (fun t ht => defects t (by simp [ht]))
    simp only [List.flatMap_cons,List.map_cons,hits_append,ht,hs,hits]
    cases h : ev (ref t) <;> simp [h,Nat.add_mul] <;> omega

/-- If actual tile rows are represented once each, every tile has n cells
and the same positive number q of cells in rows of opposite parity to its
reference row, an odd square cannot be covered. This is the reference-row
parity contradiction used by the long-width exclusion argument. -/
theorem no_reference_row_tiling (n q : Nat) (odd : n%2=1) (hq : 0<q) (leq : q≤n)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (partition : (tiles.flatMap cells).Perm (square n))
    (refs : (tiles.map ref).Perm (List.range n))
    (size : ∀ t ∈ tiles, (cells t).length = n)
    (defects : ∀ t ∈ tiles, hits (defect (ref t)) (cells t) = q) :
    False := by
  have hs := total_even tiles cells ref n q size defects
  rw [hits_perm _ partition,square_even,hits_perm _ refs,hits_perm _ refs] at hs
  have he := range_even_odd n
  rw [odd] at he
  let E := hits ev (List.range n)
  let O := hits (fun a => !(ev a)) (List.range n)
  change n*E = E*(n-q) + O*q at hs
  change E = O+1 at he
  rw [he,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at hs
  have hsum : n-q+q=n := by omega
  have hx : O*(n-q)+O*q=O*n := by rw [←Nat.mul_add,hsum]
  rw [Nat.mul_comm n O] at hs
  omega

def col (x : Nat) (c : Cell) : Bool := decide (c.1=x)

theorem filter_range_eq (n x : Nat) :
    (List.range n).filter (fun y => decide (y=x)) = if x<n then [x] else [] := by
  induction n with
  | zero => simp [List.range,List.range.loop]
  | succ n ih =>
    rw [List.range_succ,List.filter_append,ih]
    by_cases h : x < n
    · have ne : n≠x := by omega
      have ht : x < n+1 := by omega
      simp [h,ne,ht]
    · by_cases h2 : x=n
      · subst x
        simp
      · have ht : ¬x<n+1 := by omega
        have ne : n≠x := by omega
        simp [h,ne,ht]

theorem filter_rectangle_col (xs ys : List Nat) (x : Nat) :
    ((xs.flatMap fun a => ys.map fun b => (a,b)).filter (col x)) =
      ((xs.filter fun a => decide (a=x)).flatMap fun a => ys.map fun b => (a,b)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.filter_append,List.filter_map,ih]
    by_cases h : a=x
    · have hz : ys.filter (fun _ => true) = ys := List.filter_eq_self.mpr (by simp)
      simp [col,Function.comp_def,h,hz]
    · simp [col,Function.comp_def,h]

theorem square_col (n x : Nat) (hx : x<n) :
    (square n).filter (col x) = (List.range n).map fun y => (x,y) := by
  unfold square
  rw [filter_rectangle_col, filter_range_eq]
  simp [hx]

theorem tile_columns (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat) (x : Nat)
    (one : ∀ t ∈ tiles, (cells t).filter (col x) = [(x,ref t)]) :
    (tiles.flatMap cells).filter (col x) = tiles.map fun t => (x,ref t) := by
  induction tiles with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,List.filter_append,one t (by simp),ih (fun a ha => one a (by simp [ha]))]
    rfl

theorem no_common_column_reference_tiling (n q x : Nat) (odd : n%2=1)
    (hx : x<n) (hq : 0<q) (leq : q≤n)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (partition : (tiles.flatMap cells).Perm (square n))
    (one : ∀ t ∈ tiles, (cells t).filter (col x) = [(x,ref t)])
    (size : ∀ t ∈ tiles, (cells t).length = n)
    (defects : ∀ t ∈ tiles, hits (defect (ref t)) (cells t) = q) :
    False := by
  have hp := partition.filter (col x)
  rw [tile_columns tiles cells ref x one,square_col n x hx] at hp
  have hm := hp.map Prod.snd
  simp [List.map_map, Function.comp_def] at hm
  exact no_reference_row_tiling n q odd hq leq tiles cells ref partition hm size defects

theorem flatMap_length_ge (l : List α) (f : α → List β)
    (h : ∀ a ∈ l, 0<(f a).length) :
    l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem flatMap_single_length (l : List α) (f : α → List β)
    (h : ∀ a ∈ l, 0<(f a).length)
    (eq : (l.flatMap f).length = l.length) :
    ∀ a ∈ l, (f a).length = 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := h b (by simp)
    have ht : ∀ a ∈ l, 0<(f a).length := fun a ha => h a (by simp [ha])
    have hge := flatMap_length_ge l f ht
    simp only [List.flatMap_cons,List.length_append,List.length_cons] at eq
    have hb1 : (f b).length=1 := by omega
    have htl : (l.flatMap f).length = l.length := by omega
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hb1
    · exact ih ht htl a ha

theorem list_length_one_of_mem (l : List α) (x : α)
    (len : l.length=1) (mem : x∈l) : l=[x] := by
  cases l with
  | nil => simp at len
  | cons a l =>
    simp only [List.length_cons] at len
    have he : l.length=0 := by omega
    have hz := List.length_eq_zero_iff.mp he
    subst l
    have h : x=a := by simpa using mem
    subst x
    rfl

/-- The singleton column and permutation of reference rows are derived
from exact cover and one designated cell in a common column per tile. -/
theorem no_spanning_reference_tiling (n q x : Nat) (odd : n%2=1)
    (hx : x<n) (hq : 0<q) (leq : q≤n)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (spans : ∀ t ∈ tiles, (x,ref t) ∈ cells t)
    (size : ∀ t ∈ tiles, (cells t).length = n)
    (defects : ∀ t ∈ tiles, hits (defect (ref t)) (cells t) = q) :
    False := by
  let f := fun t => (cells t).filter (col x)
  have hp := partition.filter (col x)
  rw [List.filter_flatMap,square_col n x hx] at hp
  have hlen := hp.length_eq
  simp only [List.length_map,List.length_range] at hlen
  have hm : ∀ t ∈ tiles, (x,ref t) ∈ f t := by
    intro t ht
    exact List.mem_filter.mpr ⟨spans t ht, by simp [col]⟩
  have hpos : ∀ t ∈ tiles, 0<(f t).length := by
    intro t ht
    have hh := hm t ht
    cases h : f t with
    | nil => simp [h] at hh
    | cons a l => simp
  have he : (tiles.flatMap f).length=tiles.length := by simpa [f,len] using hlen
  have one := flatMap_single_length tiles f hpos he
  apply no_common_column_reference_tiling n q x odd hx hq leq tiles cells ref partition
  · intro t ht
    exact list_length_one_of_mem (f t) (x,ref t) (one t ht) (hm t ht)
  · exact size
  · exact defects

abbrev ICell := Int × Int
def asInt (c : Cell) : ICell := (c.1,c.2)
def idefect (r : Int) (c : ICell) : Bool := decide (c.2 % 2 ≠ r % 2)

structure AxisPlacement where
  flipX : Bool
  flipY : Bool
  tx : Int
  ty : Int

def AxisPlacement.row (p : AxisPlacement) (r : Int) : Int :=
    (if p.flipY then -r else r) + p.ty

def AxisPlacement.act (p : AxisPlacement) (c : ICell) : ICell :=
    ((if p.flipX then -c.1 else c.1) + p.tx, p.row c.2)

theorem idefect_transport (p : AxisPlacement) (r : Int) (c : ICell) :
    idefect (p.row r) (p.act c) = idefect r c := by
  unfold idefect AxisPlacement.act AxisPlacement.row
  simp only
  apply decide_eq_decide.mpr
  cases h : p.flipY <;> simp [h] <;> omega

theorem idefect_nat (r : Nat) (c : Cell) :
    idefect (r : Int) (asInt c) = defect r c := by
  unfold idefect asInt defect
  apply decide_eq_decide.mpr
  omega

/-- Axis-preserving congruent copies with a common column and matching
reference rows cannot exactly cover an odd square if some prototype
cell has opposite row parity. The defect count and each copy's size
are derived from actual congruence. -/
theorem no_axis_spanning_tiling (n x : Nat) (odd : n%2=1) (hx : x<n)
    (proto : List ICell) (r : Int) (size : proto.length=n)
    (defectPos : 0<hits (idefect r) proto)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (spans : ∀ t ∈ tiles, (x,ref t) ∈ cells t)
    (refs : ∀ t ∈ tiles, (ref t : Int) = (place t).row r)
    (copies : ∀ t ∈ tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  let q := hits (idefect r) proto
  have hcomp := hits_complement (idefect r) proto
  have hq : q≤n := by rw [size] at hcomp; dsimp [q]; omega
  apply no_spanning_reference_tiling n q x odd hx defectPos hq tiles cells ref len partition spans
  · intro t ht
    have hp := (copies t ht).length_eq
    simpa [size] using hp
  · intro t ht
    have hp := hits_perm (idefect (ref t : Int)) (copies t ht)
    rw [hits_map,hits_map] at hp
    have h1 : (fun a => idefect (ref t : Int) (asInt a)) = defect (ref t) := by
      funext a
      exact idefect_nat _ _
    rw [h1,refs t ht] at hp
    have h2 : (fun a => idefect ((place t).row r) ((place t).act a)) = idefect r := by
      funext a
      exact idefect_transport _ _ _
    rw [h2] at hp
    exact hp

theorem hits_pos_mem (p : α → Bool) (l : List α) (a : α)
    (ha : a∈l) (pa : p a=true) : 0<hits p l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [hits,pa]; omega
    · have hp := ih ha
      simp only [hits]
      omega

theorem vertical_edge_defect (proto : List ICell) (r : Int)
    (a b : ICell) (ha : a ∈ proto) (hb : b ∈ proto)
    (h : b.2=a.2+1) : 0<hits (idefect r) proto := by
  by_cases he : a.2%2=r%2
  · have hne : b.2%2≠r%2 := by omega
    exact hits_pos_mem _ _ b hb (by simp [idefect,hne])
  · exact hits_pos_mem _ _ a ha (by simp [idefect,he])

theorem no_axis_spanning_vertical_edge (n x : Nat) (odd : n%2=1) (hx : x<n)
    (proto : List ICell) (r : Int) (size : proto.length=n)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (adj : b.2=a.2+1)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (spans : ∀ t ∈ tiles, (x,ref t) ∈ cells t)
    (refs : ∀ t ∈ tiles, (ref t : Int) = (place t).row r)
    (copies : ∀ t ∈ tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False :=
  no_axis_spanning_tiling n x odd hx proto r size (vertical_edge_defect proto r a b ha hb adj)
    tiles cells ref place len partition spans refs copies

def rowHit (r : Int) (c : ICell) : Bool := decide (c.2=r)

theorem distinct_row_hits (l : List ICell) (a b : Int) (hne : a≠b) :
    hits (rowHit a) l + hits (rowHit b) l ≤ l.length := by
  induction l with
  | nil => simp [hits]
  | cons c l ih =>
    by_cases ha : c.2=a <;> by_cases hb : c.2=b
    · omega
    all_goals simp [hits,rowHit,ha,hb,hne,Ne.symm hne]; omega

theorem large_row_unique (l : List ICell) (a b : Int)
    (ha : l.length < 2*hits (rowHit a) l)
    (hb : l.length < 2*hits (rowHit b) l) : a=b := by
  by_cases h : a=b
  · exact h
  · have hs := distinct_row_hits l a b h
    omega

theorem rowHit_transport (p : AxisPlacement) (r : Int) (c : ICell) :
    rowHit (p.row r) (p.act c) = rowHit r c := by
  unfold rowHit AxisPlacement.act AxisPlacement.row
  simp only
  apply decide_eq_decide.mpr
  cases h : p.flipY <;> simp [h] <;> omega

theorem no_axis_large_row_tiling (n x : Nat) (odd : n%2=1) (hx : x<n)
    (proto : List ICell) (r : Int) (size : proto.length=n)
    (large : n<2*hits (rowHit r) proto)
    (a b : ICell) (ha : a∈proto) (hb : b∈proto) (adj : b.2=a.2+1)
    (tiles : List τ) (cells : τ → List Cell) (ref : τ → Nat)
    (place : τ → AxisPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (spans : ∀ t ∈ tiles, (x,ref t) ∈ cells t)
    (larges : ∀ t ∈ tiles, n<2*hits (rowHit (ref t : Int)) ((cells t).map asInt))
    (copies : ∀ t ∈ tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) :
    False := by
  apply no_axis_spanning_vertical_edge n x odd hx proto r size a b ha hb adj
    tiles cells ref place len partition spans
  · intro t ht
    have hv := (copies t ht).length_eq
    simp only [List.length_map,size] at hv
    apply large_row_unique ((cells t).map asInt)
    · simpa [hv] using larges t ht
    · have hp := hits_perm (rowHit ((place t).row r)) (copies t ht)
      conv at hp => rhs; rw [hits_map]
      have he : (fun a => rowHit ((place t).row r) ((place t).act a)) = rowHit r := by
        funext a
        exact rowHit_transport _ _ _
      rw [he] at hp
      simpa [hv,hp] using large
  · exact copies

#print axioms no_axis_large_row_tiling
#print axioms no_axis_spanning_vertical_edge
#print axioms no_axis_spanning_tiling
#print axioms no_reference_row_tiling
#print axioms no_common_column_reference_tiling
#print axioms no_spanning_reference_tiling
end RowParity
