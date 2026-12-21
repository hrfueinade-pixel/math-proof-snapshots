import ShiftMask
namespace RowParity
open FiniteCover
theorem shiftTree_reject_tiling (n : Nat) (s : List ICell) (tree : RejectTree Nat)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nn : ∀ a∈s,0≤a.1 ∧ 0≤a.2)
    (checked : checkMask (shiftMasks n s) n (maskOf (boardIds n)) tree=true)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) : False := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap] using partition.map asInt
  let ids := ts.map (fun l=>l.map (cellId n))
  have ci : ids.flatten.Perm (boardIds n) := by
    simpa [ids,boardIds,List.map_flatMap,List.flatMap] using cov.map (cellId n)
  refine checkMask_reject _ _ _ _ ids (id_nodup n _ (iboard_nodup n) (fun _ h=>h)) ci ?_ checked
  intro c hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  have cp := copies t ht
  have cand : s.map (place t).act∈candidatesBox n s :=
    candidateBox_mem n s (place t) zeroX zeroY nn (fun a ha=>cov.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩))
  obtain ⟨q,hq,he⟩ := List.mem_map.mp cand
  have hshift := candidate_shift_mem n s q nn hq
  rw [he] at hshift
  rw [mask_perm (cp.map (cellId n))]
  exact hshift

#print axioms shiftTree_reject_tiling
end RowParity
