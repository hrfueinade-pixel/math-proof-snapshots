import BoxPlacements
import MinCover
namespace RowParity
open FiniteCover
theorem tiling_implies_boxSearch (n : Nat) (s : List ICell)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nonneg : ∀ a∈s,0≤a.1 ∧ 0≤a.2)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) :
    searchMin (candidatesBox n s) n (iboard n)=true := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap] using partition.map asInt
  apply searchMin_complete _ _ _ ts (iboard_nodup n) cov (by simp [ts,len])
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  have cp := copies t ht
  refine ⟨s.map (place t).act,candidateBox_mem n s (place t) zeroX zeroY nonneg ?_,cp⟩
  intro a ha
  exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩)
#print axioms tiling_implies_boxSearch
end RowParity
