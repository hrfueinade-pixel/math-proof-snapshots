import FinitePlacements
namespace FiniteCover

def options [DecidableEq α] (cs : List (List α)) (rem : List α) (x : α) :
    List (List α) := cs.filter fun c => decide (x∈c) && c.all (fun a=>decide (a∈rem))

def pickPivot [DecidableEq α] (cs : List (List α)) (rem : List α) (x : α) : List α → α
  | [] => x
  | y::ys =>
      let z := pickPivot cs rem y ys
      if (options cs rem x).length≤(options cs rem z).length then x else z

theorem pivot_mem [DecidableEq α] (cs : List (List α)) (rem : List α) (x : α) (xs : List α) :
    pickPivot cs rem x xs ∈ x::xs := by
  induction xs generalizing x with
  | nil => simp [pickPivot]
  | cons y ys ih =>
    simp only [pickPivot]
    split
    · simp
    · exact List.mem_cons_of_mem _ (ih y)

def searchMin [DecidableEq α] (cs : List (List α)) : Nat → List α → Bool
  | 0, rem => rem.isEmpty
  | _+1, [] => true
  | k+1, x::xs =>
    let rem := x::xs
    let pivot := pickPivot cs rem x xs
    (options cs rem pivot).any fun c => searchMin cs k (rem.filter (fun a=>decide (a∉c)))

theorem searchMin_complete [DecidableEq α] (cs : List (List α)) (fuel : Nat)
    (rem : List α) (ts : List (List α))
    (nr : rem.Nodup) (cov : ts.flatten.Perm rem) (lt : ts.length ≤ fuel)
    (cand : ∀ t∈ts, ∃ c∈cs, t.Perm c) :
    searchMin cs fuel rem = true := by
  induction fuel generalizing rem ts with
  | zero =>
    have h : ts = [] := List.length_eq_zero_iff.mp (by omega)
    subst ts
    have he : rem = [] := List.length_eq_zero_iff.mp (by simpa using cov.length_eq.symm)
    subst rem
    rfl
  | succ k ih =>
    cases rem with
    | nil => rfl
    | cons x xs =>
      let a := pickPivot cs (x::xs) x xs
      have hx : a∈ts.flatten := cov.mem_iff.mpr (pivot_mem cs (x::xs) x xs)
      obtain ⟨t, ht, hxt⟩ := List.mem_flatten.mp hx
      obtain ⟨c, hc, pc⟩ := cand t ht
      obtain ⟨rest, prest, hrest⟩ := extract t ts ht
      have p := prest.flatten
      simp only [List.flatten_cons] at p
      have nn : (t ++ rest.flatten).Nodup :=
        p.nodup_iff.mp (cov.nodup_iff.mpr nr)
      have disj := List.pairwise_append.mp nn
      have hcc : ∀ b∈c, b ∈ x::xs := by
        intro b hb
        exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨t,ht,pc.mem_iff.mpr hb⟩)
      have filterLeft : t.filter (fun b => decide (b ∉ c)) = [] := by
        apply List.filter_eq_nil.mpr
        intro b hb
        simp [pc.mem_iff.mp hb]
      have filterRight : rest.flatten.filter (fun b => decide (b ∉ c)) = rest.flatten := by
        apply List.filter_eq_self.mpr
        intro b hb
        apply decide_eq_true
        intro hbc
        exact disj.2.2 b (pc.mem_iff.mpr hbc) b hb rfl
      have pp := (p.symm.trans cov).filter (fun b => decide (b ∉ c))
      rw [List.filter_append,filterLeft,filterRight,List.nil_append] at pp
      have hlen := prest.length_eq
      simp only [List.length_cons] at hlen
      have rec := ih _ _ (nr.sublist List.filter_sublist) pp (by omega)
        (fun b hb => cand b (hrest b hb))
      change (options cs (x::xs) a).any _=true
      apply List.any_eq_true.mpr
      refine ⟨c,?_,rec⟩
      apply List.mem_filter.mpr
      exact ⟨hc,by rw [show decide (a∈c)=true from decide_eq_true (pc.mem_iff.mp hxt),
        List.all_eq_true.mpr (fun b hb=>decide_eq_true (hcc b hb))]; rfl⟩

end FiniteCover
namespace RowParity
open FiniteCover
theorem tiling_implies_searchMin (n : Nat) (s : List ICell)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nd : (iboard n).Nodup)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) :
    searchMin (candidates n s) n (iboard n)=true := by
  let ts := tiles.map (fun t => (cells t).map asInt)
  have cov : ts.flatten.Perm (iboard n) := by
    simpa [ts,iboard,List.map_flatMap,List.flatMap] using partition.map asInt
  apply searchMin_complete _ _ _ ts nd cov (by simp [ts,len])
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  have cp := copies t ht
  refine ⟨s.map (place t).act,candidate_mem n s (place t) zeroX zeroY ?_,cp⟩
  intro a ha
  exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,cp.mem_iff.mpr ha⟩)
#print axioms tiling_implies_searchMin
end RowParity
