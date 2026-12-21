import Std.Tactic
namespace FiniteCover

def search [DecidableEq α] (cs : List (List α)) : Nat → List α → Bool
  | 0, rem => rem.isEmpty
  | _+1, [] => true
  | k+1, x::xs =>
     cs.any fun c => decide (x ∈ c) &&
       c.all (fun a => decide (a ∈ x::xs)) &&
       search cs k ((x::xs).filter (fun a => decide (a ∉ c)))

theorem extract {α : Type u} (t : α) (ts : List α) (ht : t∈ts) : ∃ rest, ts.Perm (t::rest) ∧ ∀ a∈rest, a∈ts := by
  induction ts with
  | nil => simp at ht
  | cons a l ih =>
    rcases List.mem_cons.mp ht with h|h
    · subst a; exact ⟨l, List.Perm.refl _, fun b hb => List.mem_cons_of_mem _ hb⟩
    · obtain ⟨r,p,qr⟩ := ih h
      refine ⟨a::r,(p.cons a).trans (List.Perm.swap t a r), ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with e|e
      · simp [e]
      · exact List.mem_cons_of_mem _ (qr b e)

theorem search_complete [DecidableEq α] (cs : List (List α)) (fuel : Nat)
    (rem : List α) (ts : List (List α))
    (nr : rem.Nodup) (cov : ts.flatten.Perm rem) (lt : ts.length ≤ fuel)
    (cand : ∀ t∈ts, ∃ c∈cs, t.Perm c) :
    search cs fuel rem = true := by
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
      have hx : x ∈ ts.flatten := cov.mem_iff.mpr (by simp)
      obtain ⟨t, ht, hxt⟩ := List.mem_flatten.mp hx
      obtain ⟨c, hc, pc⟩ := cand t ht
      obtain ⟨rest, prest, hrest⟩ := extract t ts ht
      have p := prest.flatten
      simp only [List.flatten_cons] at p
      have nn : (t ++ rest.flatten).Nodup :=
        p.nodup_iff.mp (cov.nodup_iff.mpr nr)
      have disj := List.pairwise_append.mp nn
      have hcc : ∀ a∈c, a ∈ x::xs := by
        intro a ha
        exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨t,ht,pc.mem_iff.mpr ha⟩)
      have filterLeft : t.filter (fun a => decide (a ∉ c)) = [] := by
        apply List.filter_eq_nil.mpr
        intro a ha
        simp [pc.mem_iff.mp ha]
      have filterRight : rest.flatten.filter (fun a => decide (a ∉ c)) = rest.flatten := by
        apply List.filter_eq_self.mpr
        intro a ha
        apply decide_eq_true
        intro hac
        exact disj.2.2 a (pc.mem_iff.mpr hac) a ha rfl
      have pp := (p.symm.trans cov).filter (fun a => decide (a ∉ c))
      rw [List.filter_append,filterLeft,filterRight,List.nil_append] at pp
      have hlen := prest.length_eq
      simp only [List.length_cons] at hlen
      have rec := ih _ _ (nr.sublist List.filter_sublist) pp (by omega)
        (fun a ha => cand a (hrest a ha))
      simp only [search,List.any_eq_true]
      refine ⟨c,hc,?_⟩
      have hall : c.all (fun a => decide (a ∈ x::xs)) = true := List.all_eq_true.mpr (fun a ha => decide_eq_true (hcc a ha))
      rw [show decide (x∈c)=true from decide_eq_true (pc.mem_iff.mp hxt), hall, rec]
      rfl

#print axioms search_complete
end FiniteCover
