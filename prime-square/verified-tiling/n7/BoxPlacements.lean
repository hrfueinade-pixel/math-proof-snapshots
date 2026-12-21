import FinitePlacements
namespace RowParity
open FiniteCover

def placementsBox (n w h : Nat) : List FullPlacement :=
 [false,true].flatMap fun sw =>
  [false,true].flatMap fun fx =>
   [false,true].flatMap fun fy =>
     let a := if sw then h else w
     let b := if sw then w else h
     (List.range (n-a+1)).flatMap fun (x : Nat) =>
       (List.range (n-b+1)).map fun (y : Nat) =>
       ⟨sw,⟨fx,fy,((x + if fx then a-1 else 0 : Nat):Int),((y + if fy then b-1 else 0 : Nat):Int)⟩⟩

def candidatesBox (n w h : Nat) (s : List ICell) : List (List ICell) :=
  (placementsBox n w h).map (fun p => s.map p.act)

theorem box_mem (n w h : Nat) (hw : 0<w ∧ w≤n) (hh : 0<h ∧ h≤n)
    (p : FullPlacement)
    (lx : 0≤p.axis.tx-(if p.axis.flipX then ((if p.swap then h else w)-1 : Nat) else 0:Nat))
    (ux : p.axis.tx-(if p.axis.flipX then ((if p.swap then h else w)-1:Nat) else 0:Nat) < (n-(if p.swap then h else w)+1:Nat))
    (ly : 0≤p.axis.ty-(if p.axis.flipY then ((if p.swap then w else h)-1:Nat) else 0:Nat))
    (uy : p.axis.ty-(if p.axis.flipY then ((if p.swap then w else h)-1:Nat) else 0:Nat) < (n-(if p.swap then w else h)+1:Nat)) :
    p∈placementsBox n w h := by
  rcases p with ⟨sw,⟨fx,fy,tx,ty⟩⟩
  let a:= if sw then h else w
  let b:= if sw then w else h
  let dx : Nat := if fx then a-1 else 0
  let dy : Nat := if fy then b-1 else 0
  change 0≤tx-(dx:Int) at lx
  change tx-(dx:Int)<(n-a+1:Nat) at ux
  change 0≤ty-(dy:Int) at ly
  change ty-(dy:Int)<(n-b+1:Nat) at uy
  unfold placementsBox
  apply List.mem_flatMap.mpr
  refine ⟨sw,by cases sw <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fx,by cases fx <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fy,by cases fy <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(tx-(dx:Int)).toNat,List.mem_range.mpr (by change (tx-(dx:Int)).toNat<n-a+1;omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨(ty-(dy:Int)).toNat,List.mem_range.mpr (by change (ty-(dy:Int)).toNat<n-b+1;omega),?_⟩
  congr 2
  · change (((tx-(dx:Int)).toNat+dx:Nat):Int)=tx
    omega
  · change (((ty-(dy:Int)).toNat+dy:Nat):Int)=ty
    omega

theorem candidateBox_mem (n w h : Nat) (hw : 0<w ∧ w≤n) (hh : 0<h ∧ h≤n)
    (s : List ICell) (p : FullPlacement)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (maxX : ∃ a∈s,a.1=(w-1:Nat)) (maxY : ∃ a∈s,a.2=(h-1:Nat))
    (inside : ∀ a∈s.map p.act,a∈iboard n) :
    s.map p.act ∈ candidatesBox n w h s := by
  obtain ⟨a,ha,hax⟩ := zeroX
  obtain ⟨b,hb,hby⟩ := zeroY
  obtain ⟨c,hc,hcx⟩ := maxX
  obtain ⟨d,hd,hdy⟩ := maxY
  have ba := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have bb := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
  have bc := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  have bd := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨d,hd,rfl⟩))
  apply List.mem_map.mpr
  refine ⟨p,box_mem n w h hw hh p ?_ ?_ ?_ ?_,rfl⟩ <;>
    cases hs:p.swap <;> cases hx:p.axis.flipX <;> cases hy:p.axis.flipY <;>
    simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,hs,hx,hy,hax,hby,hcx,hdy] at * <;> omega

#print axioms candidateBox_mem
end RowParity

namespace RowParity
open FiniteCover
theorem tiling_implies_searchBox (n w h : Nat) (hw : 0<w ∧ w≤n) (hh : 0<h ∧ h≤n) (s : List ICell)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (maxX : ∃ a∈s,a.1=(w-1:Nat)) (maxY : ∃ a∈s,a.2=(h-1:Nat))
    (nd : (iboard n).Nodup)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) :
    search (candidatesBox n w h s) n (iboard n)=true := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap] using partition.map asInt
  apply search_complete _ _ _ ts nd cov (by simp [ts,len])
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  have cp := copies t ht
  refine ⟨s.map (place t).act,candidateBox_mem n w h hw hh s (place t) zeroX zeroY maxX maxY ?_,cp⟩
  intro a ha
  exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩)
#print axioms tiling_implies_searchBox
end RowParity
