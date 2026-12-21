import BoxBridge
namespace FiniteCover

inductive RejectTree (α : Type) where
  | node (pivot : α) (kids : List (RejectTree α))

def checkTree [DecidableEq α] (cs : List (List α)) : Nat → List α → RejectTree α → Bool
  | 0, _, _ => false
  | k+1, rem, .node a kids =>
    let opts := options cs rem a
    decide (a∈rem) && decide (opts.length=kids.length) &&
      (opts.zip kids).all (fun (c,tree)=> checkTree cs k (rem.filter (fun b=>decide (b∉c))) tree)

theorem zip_cover_left (cs : List α) (ts : List β) (len : cs.length=ts.length)
    (c : α) (hc : c∈cs) : ∃ t, (c,t)∈cs.zip ts := by
  induction cs generalizing ts with
  | nil => simp at hc
  | cons a s ih =>
    cases ts with
    | nil => simp at len
    | cons b t =>
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨b,by simp⟩
      · have hl : s.length=t.length := by simpa using len
        obtain ⟨v,hv⟩:=ih t hl hc
        exact ⟨v,by simp [hv]⟩

theorem checkTree_reject [DecidableEq α] (cs : List (List α)) (fuel : Nat)
    (rem : List α) (tree : RejectTree α) (ts : List (List α))
    (nr : rem.Nodup) (cov : ts.flatten.Perm rem)
    (cand : ∀ t∈ts, ∃ c∈cs, t.Perm c)
    (checked : checkTree cs fuel rem tree=true) : False := by
  induction fuel generalizing rem tree ts with
  | zero => simp [checkTree] at checked
  | succ k ih =>
    cases tree with
    | node a kids =>
      let opts := options cs rem a
      change (decide (a∈rem) && decide (opts.length=kids.length) &&
        (opts.zip kids).all (fun (c,tree)=> checkTree cs k (rem.filter (fun b=>decide (b∉c))) tree))=true at checked
      have h := Bool.and_eq_true_iff.mp checked
      have ha := Bool.and_eq_true_iff.mp h.1
      have hx : a∈ts.flatten := cov.mem_iff.mpr (of_decide_eq_true ha.1)
      obtain ⟨t, ht, hxt⟩ := List.mem_flatten.mp hx
      obtain ⟨c, hc, pc⟩ := cand t ht
      obtain ⟨rest, prest, hrest⟩ := extract t ts ht
      have p := prest.flatten
      simp only [List.flatten_cons] at p
      have nn : (t ++ rest.flatten).Nodup :=
        p.nodup_iff.mp (cov.nodup_iff.mpr nr)
      have disj := List.pairwise_append.mp nn
      have hcc : ∀ b∈c,b∈rem := by
        intro b hb
        exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨t,ht,pc.mem_iff.mpr hb⟩)
      have optmem : c∈opts := by
        apply List.mem_filter.mpr
        exact ⟨hc,by rw [show decide (a∈c)=true from decide_eq_true (pc.mem_iff.mp hxt),
          List.all_eq_true.mpr (fun b hb=>decide_eq_true (hcc b hb))]; rfl⟩
      obtain ⟨kid,hkid⟩ := zip_cover_left opts kids (of_decide_eq_true ha.2) c optmem
      have rec := List.all_eq_true.mp h.2 (c,kid) hkid
      have filterLeft : t.filter (fun b=>decide (b∉c))=[] := by
        apply List.filter_eq_nil.mpr
        intro b hb
        simp [pc.mem_iff.mp hb]
      have filterRight : rest.flatten.filter (fun b=>decide (b∉c))=rest.flatten := by
        apply List.filter_eq_self.mpr
        intro b hb
        apply decide_eq_true
        intro hbc
        exact disj.2.2 b (pc.mem_iff.mpr hbc) b hb rfl
      have pp := (p.symm.trans cov).filter (fun b=>decide (b∉c))
      rw [List.filter_append,filterLeft,filterRight,List.nil_append] at pp
      exact ih _ kid rest (nr.sublist List.filter_sublist) pp
        (fun b hb=>cand b (hrest b hb)) rec

end FiniteCover
namespace RowParity
open FiniteCover

theorem boxTree_reject_tiling (n : Nat) (s : List ICell) (tree : RejectTree ICell)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nn : ∀ a∈s,0≤a.1 ∧ 0≤a.2)
    (checked : checkTree (candidatesBox n s) n (iboard n) tree=true)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) : False := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap] using partition.map asInt
  refine checkTree_reject _ _ _ _ ts (iboard_nodup n) cov ?_ checked
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  have cp := copies t ht
  refine ⟨s.map (place t).act,candidateBox_mem n s (place t) zeroX zeroY nn ?_,cp⟩
  intro a ha
  exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩)
#print axioms boxTree_reject_tiling
end RowParity
