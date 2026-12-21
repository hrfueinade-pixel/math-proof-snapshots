import MixedBridge
import FiniteCover
namespace RowParity
open FiniteCover
def iboard (n : Nat) : List ICell := (square n).map asInt

def placements (n : Nat) : List FullPlacement :=
  [false,true].flatMap fun sw =>
    [false,true].flatMap fun fx =>
      [false,true].flatMap fun fy =>
        (List.range n).flatMap fun (x : Nat) =>
          (List.range n).map fun (y : Nat) => ⟨sw,⟨fx,fy,(x:Int),(y:Int)⟩⟩

def candidates (n : Nat) (s : List ICell) : List (List ICell) :=
  ((placements n).map (fun p => s.map p.act)).filter
    (fun c => c.all fun a => decide (0≤a.1 ∧ a.1<n ∧ 0≤a.2 ∧ a.2<n))

theorem placement_mem (n : Nat) (p : FullPlacement)
    (hx : 0≤p.axis.tx ∧ p.axis.tx<n) (hy : 0≤p.axis.ty ∧ p.axis.ty<n) :
    p∈placements n := by
  unfold placements
  rcases p with ⟨sw,⟨fx,fy,tx,ty⟩⟩
  simp only at hx hy
  apply List.mem_flatMap.mpr
  refine ⟨sw,by cases sw <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fx,by cases fx <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fy,by cases fy <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨tx.toNat,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  exact ⟨ty.toNat,List.mem_range.mpr (by omega),by simp [Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hy.1]⟩

theorem iboard_bound (n : Nat) (a : ICell) (h : a∈iboard n) :
    0≤a.1 ∧ a.1<n ∧ 0≤a.2 ∧ a.2<n := by
  obtain ⟨b,hb,hba⟩ := List.mem_map.mp h
  subst a
  obtain ⟨x,hx,hxb⟩ := List.mem_flatMap.mp hb
  obtain ⟨y,hy,hyb⟩ := List.mem_map.mp hxb
  subst b
  simp [asInt] at *
  omega

theorem candidate_mem (n : Nat) (s : List ICell) (p : FullPlacement)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (inside : ∀ a∈s.map p.act,a∈iboard n) :
    s.map p.act ∈ candidates n s := by
  obtain ⟨a,ha,hax⟩ := zeroX
  obtain ⟨b,hb,hby⟩ := zeroY
  have ba := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have bb := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
  have hx : 0≤p.axis.tx ∧ p.axis.tx<n := by
    cases h : p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hax,hby] at ba bb <;> omega
  have hy : 0≤p.axis.ty ∧ p.axis.ty<n := by
    cases h : p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hax,hby] at ba bb <;> omega
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p,placement_mem n p hx hy,rfl⟩,
      List.all_eq_true.mpr fun a ha => decide_eq_true (iboard_bound n a (inside a ha))⟩

#print axioms candidate_mem
end RowParity

namespace RowParity
open FiniteCover
theorem tiling_implies_search (n : Nat) (s : List ICell)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nd : (iboard n).Nodup)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) :
    search (candidates n s) n (iboard n)=true := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap] using partition.map asInt
  apply search_complete _ _ _ ts nd cov (by simp [ts,len])
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  have cp := copies t ht
  refine ⟨s.map (place t).act,candidate_mem n s (place t) zeroX zeroY ?_,cp⟩
  intro a ha
  exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩)
#print axioms tiling_implies_search
end RowParity
