import Reach
namespace RowParity
def shapeOptionsAdj : Nat → Nat → List (List ICell)
  | 0, k => if k=0 then [[]] else []
  | w+1,k => (colChoices w).flatMap fun col =>
      if col.length+w≤k then ((shapeOptionsAdj w (k-col.length)).filter (fun s => w==0 || col.any (fun a=>s.any (fun b=>decide (b.1=(w-1:Nat) ∧ b.2=a.2))))).map (fun s => col++s) else []

theorem shapeOptionsAdj_complete (w k : Nat) (s : List ICell) (nd : s.Nodup)
    (size : s.length=k) (bounds : ∀ c∈s,0≤c.1 ∧ c.1<(w:Int) ∧ 0≤c.2 ∧ c.2≤2)
    (cols : ∀ j<w, ∃ c∈s, c.1=(j:Int))
    (joins : ∀ j : Nat, j+1<w → ∃ y : Int, ((j:Int),y)∈s ∧ (((j+1:Nat):Int),y)∈s) :
    ∃ z∈shapeOptionsAdj w k, s.Perm z := by
  induction w generalizing s k with
  | zero =>
    have hs : s=[] := by
      cases s with
      | nil => rfl
      | cons a l =>
        have ha:=bounds a (by simp)
        omega
    subst s
    simp at size
    subst k
    exact ⟨[],by simp [shapeOptionsAdj],List.Perm.refl _⟩
  | succ w ih =>
    let c := s.filter (fun a => decide (a.1=(w:Int)))
    let r := s.filter (fun a => !(decide (a.1=(w:Int))))
    have p : (c++r).Perm s := List.filter_append_perm _ _
    have hc : ∀ a∈c,a.1=w ∧ 0≤a.2 ∧ a.2≤2 := by
      intro a ha
      have h := List.mem_filter.mp ha
      exact ⟨of_decide_eq_true h.2,(bounds a h.1).2.2⟩
    have hn : c≠[] := by
      obtain ⟨a,ha,hax⟩ := cols w (by omega)
      have hm : a∈c := List.mem_filter.mpr ⟨ha,by simp [hax]⟩
      intro h; rw [h] at hm; simp at hm
    obtain ⟨z,hz,hp⟩ := colChoice_complete w c (nd.sublist List.filter_sublist) hn hc
    have lens := p.length_eq
    simp only [List.length_append,size] at lens
    have lz:=hp.length_eq
    have hr : ∀ a∈r,0≤a.1 ∧ a.1<(w:Int) ∧ 0≤a.2 ∧ a.2≤2 := by
      intro a ha
      have hh := List.mem_filter.mp ha
      have hb := bounds a hh.1
      simp at hh
      omega
    have rc : ∀ j<w, ∃ a∈r,a.1=(j:Int) := by
      intro j hj
      obtain ⟨a,ha,hax⟩ := cols j (by omega)
      exact ⟨a,List.mem_filter.mpr ⟨ha,by simp [hax];omega⟩,hax⟩
    have minr : w≤r.length := by
      let rx := r.map (fun a=>a.1.toNat)
      have hcov : ∀ j∈List.range w,j∈rx := by
        intro j hj
        obtain ⟨a,ha,hax⟩ := rc j (List.mem_range.mp hj)
        exact List.mem_map.mpr ⟨a,ha,by simp [hax]⟩
      have hh := AxisForce.cover_length (List.range w) rx List.nodup_range hcov
      simpa [rx] using hh
    have rjoin : ∀ j : Nat, j+1<w → ∃ y : Int, ((j:Int),y)∈r ∧ (((j+1:Nat):Int),y)∈r := by
      intro j hj
      obtain ⟨y,h1,h2⟩ := joins j (by omega)
      refine ⟨y,List.mem_filter.mpr ⟨h1,?_⟩,List.mem_filter.mpr ⟨h2,?_⟩⟩ <;> simp <;> omega
    obtain ⟨q,hq,hqr⟩ := ih (k-z.length) r (nd.sublist List.filter_sublist) (by omega) hr rc rjoin
    refine ⟨z++q, ?_, p.symm.trans (hp.append hqr)⟩
    apply List.mem_flatMap.mpr
    refine ⟨z,hz,?_⟩
    simp only [show z.length+w≤k by omega,if_true]
    apply List.mem_map.mpr
    refine ⟨q,List.mem_filter.mpr ⟨hq,?_⟩,rfl⟩
    by_cases hw : w=0
    · simp [hw]
    · obtain ⟨y,h1,h2⟩ := joins (w-1) (by omega)
      have h2' : ((w:Int),y)∈s := by
        have he : w-1+1=w := by omega
        rw [he] at h2
        exact h2
      have hz' : ((w:Int),y)∈z := hp.mem_iff.mp (List.mem_filter.mpr ⟨h2',by simp⟩)
      have hq' : (((w-1:Nat):Int),y)∈q := hqr.mem_iff.mp (List.mem_filter.mpr ⟨h1,by simp;omega⟩)
      have ex : z.any (fun a=>q.any (fun b=>decide (b.1=(w-1:Nat) ∧ b.2=a.2)))=true :=
        List.any_eq_true.mpr ⟨_,hz',List.any_eq_true.mpr ⟨_,hq',by simp⟩⟩
      rw [ex]
      simp


theorem iwalk_horiz_cross (s : List ICell) (u v : ICell) (w : IWalk s u v)
    (j : Int) (lo : u.1≤j) (hi : j<v.1) : ∃ y, (j,y)∈s ∧ (j+1,y)∈s := by
  induction w with
  | nil a hm => omega
  | @cons a b c ham hbm adj w ih =>
    by_cases hbx : b.1≤j
    · exact ih hbx hi
    · unfold IAdj at adj
      have ha : a.1=j := by omega
      have hb : b.1=j+1 := by omega
      have hy : a.2=b.2 := by omega
      exact ⟨a.2,by simpa [←ha] using ham,by simpa [←hb,hy] using hbm⟩

def shapesAdj (n : Nat) : List (List ICell) :=
  (shapeOptionsAdj (n-2) n).filter (fun s=>s.any (fun c=>decide (c.2=0)) && connectedReach s)

theorem shapesAdj_complete (n : Nat) (s : List ICell) (nd : s.Nodup) (size : s.length=n)
    (conn : IConnected s)
    (bounds : ∀ c∈s,0≤c.1 ∧ c.1<((n-2:Nat):Int) ∧ 0≤c.2 ∧ c.2≤2)
    (cols : ∀ j<n-2, ∃ c∈s,c.1=(j:Int))
    (zeroY : ∃ c∈s,c.2=0) :
    ∃ z∈shapesAdj n,s.Perm z := by
  have joins : ∀ j : Nat,j+1<n-2 → ∃ y : Int, ((j:Int),y)∈s ∧ (((j+1:Nat):Int),y)∈s := by
    intro j hj
    obtain ⟨a,ha,hax⟩ := cols j (by omega)
    obtain ⟨b,hb,hbx⟩ := cols (j+1) hj
    obtain ⟨y,h1,h2⟩ := iwalk_horiz_cross s a b (conn a ha b hb) j (by omega) (by omega)
    exact ⟨y,h1,by simpa using h2⟩
  obtain ⟨z,hz,p⟩ := shapeOptionsAdj_complete (n-2) n s nd size bounds cols joins
  obtain ⟨c,hc,cy⟩ := zeroY
  have hc' : z.any (fun c=>decide (c.2=0))=true := List.any_eq_true.mpr ⟨c,p.mem_iff.mp hc,by simp [cy]⟩
  refine ⟨z,List.mem_filter.mpr ⟨hz,?_⟩,p⟩
  rw [hc',connectedReach_complete z (p.nodup nd) (iconn_perm p conn)]
  rfl
#print axioms shapesAdj_complete
end RowParity
