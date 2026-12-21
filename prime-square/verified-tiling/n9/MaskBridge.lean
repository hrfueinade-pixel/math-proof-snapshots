import MaskCover
namespace RowParity
open FiniteCover

def cellId (n : Nat) (a : ICell) : Nat := n*a.1.toNat+a.2.toNat

theorem cellId_inj_on_board (n : Nat) {a b : ICell} (ha : a∈iboard n) (hb : b∈iboard n)
    (e : cellId n a=cellId n b) : a=b := by
  have ba := iboard_bound n a ha
  have bb := iboard_bound n b hb
  have hay : a.2.toNat<n := by omega
  have hby : b.2.toNat<n := by omega
  unfold cellId at e
  have hx : a.1.toNat=b.1.toNat := by
    by_cases h : a.1.toNat=b.1.toNat
    · exact h
    · by_cases hlt : a.1.toNat<b.1.toNat
      · have hh : n*(a.1.toNat+1)≤n*b.1.toNat := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add,Nat.mul_one] at hh
        omega
      · have hh : n*(b.1.toNat+1)≤n*a.1.toNat := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add,Nat.mul_one] at hh
        omega
  rw [hx] at e
  apply Prod.ext <;> omega

theorem id_nodup (n : Nat) (s : List ICell) (nd : s.Nodup)
    (inside : ∀ a∈s,a∈iboard n) : (s.map (cellId n)).Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have hh:=List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      have hab := cellId_inj_on_board n (inside b (by simp [hb])) (inside a (by simp)) he
      exact hh.1 (hab ▸ hb)
    · exact ih hh.2 (fun b hb=>inside b (by simp [hb]))

def dedupMasks : List Nat → List Nat
  | [] => []
  | a::l => if a∈l then dedupMasks l else a::dedupMasks l

theorem dedupMasks_mem (a : Nat) (l : List Nat) : a∈dedupMasks l ↔ a∈l := by
  induction l with
  | nil => simp [dedupMasks]
  | cons b l ih =>
    by_cases h : b∈l
    · simp [dedupMasks,h,ih]
      intro e; rw [e]; exact h
    · simp [dedupMasks,h,ih]

def boardIds (n : Nat) : List Nat := (iboard n).map (cellId n)

def candidateMasks (n : Nat) (s : List ICell) : List Nat :=
  dedupMasks ((candidatesBox n s).map (fun c=>maskOf (c.map (cellId n))))

theorem maskTree_reject_tiling (n : Nat) (s : List ICell) (tree : RejectTree Nat)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nn : ∀ a∈s,0≤a.1 ∧ 0≤a.2)
    (checked : checkMask (candidateMasks n s) n (maskOf (boardIds n)) tree=true)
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
  unfold candidateMasks
  apply (dedupMasks_mem _ _).mpr
  exact List.mem_map.mpr ⟨_,cand,(mask_perm (cp.map (cellId n))).symm⟩

#print axioms maskTree_reject_tiling
end RowParity
