import FiniteNormalize
namespace RowParity

theorem count_one_of_nodup {α : Type} [DecidableEq α] (s : List α) (nd : s.Nodup)
    (a : α) (ha : a∈s) : s.count a=1 := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    have hnd := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [List.count_cons, List.count_eq_zero_of_not_mem hnd.1]
    · have hne : b≠a := by intro h; rw [h] at hnd; exact hnd.1 ha
      simp [List.count_cons, hne, ih hnd.2 ha]

theorem perm_of_same_mem {α : Type} [DecidableEq α] (s t : List α)
    (ns : s.Nodup) (nt : t.Nodup) (same : ∀ a, a∈s ↔ a∈t) : s.Perm t := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases h : a∈s
  · rw [count_one_of_nodup s ns a h,count_one_of_nodup t nt a ((same a).mp h)]
  · rw [List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem (fun ht => h ((same a).mpr ht))]

def columnCells (x : Nat) : List ICell := [(x,0),(x,1),(x,2)]

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::l => subsets l ++ (subsets l).map (List.cons a)

theorem filter_mem_subsets {α : Type} (p : α → Bool) (l : List α) :
    l.filter p ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons a l ih =>
    cases h : p a <;> simp [subsets,h,ih]

def colChoices (x : Nat) : List (List ICell) :=
  (subsets (columnCells x)).filter (fun s => !s.isEmpty)

def shapeOptions : Nat → Nat → List (List ICell)
  | 0, k => if k=0 then [[]] else []
  | w+1,k => (colChoices w).flatMap fun col =>
      if col.length+w≤k then (shapeOptions w (k-col.length)).map (fun s => col++s) else []

theorem columnCells_nodup (x : Nat) : (columnCells x).Nodup := by
  simp [columnCells]

theorem colChoice_complete (x : Nat) (s : List ICell) (nd : s.Nodup)
    (nonempty : s≠[]) (bounds : ∀ c∈s,c.1=x ∧ 0≤c.2 ∧ c.2≤2) :
    ∃ c∈colChoices x, s.Perm c := by
  let col := (columnCells x).filter (fun c => decide (c∈s))
  have hperm : s.Perm col := by
    apply perm_of_same_mem s col nd ((columnCells_nodup x).sublist List.filter_sublist)
    intro a
    simp only [col,List.mem_filter,decide_eq_true_eq]
    refine ⟨fun ha => ⟨?_,ha⟩,fun h => h.2⟩
    have hb := bounds a ha
    rcases a with ⟨ax,ay⟩
    simp [columnCells] at *
    omega
  have hn : col≠[] := by intro he; have hl:=hperm.length_eq; rw [he] at hl; exact nonempty (List.length_eq_zero_iff.mp hl)
  exact ⟨col,List.mem_filter.mpr ⟨filter_mem_subsets _ _,by simp [hn]⟩,hperm⟩

theorem shapeOptions_complete (w k : Nat) (s : List ICell) (nd : s.Nodup)
    (size : s.length=k) (bounds : ∀ c∈s,0≤c.1 ∧ c.1<(w:Int) ∧ 0≤c.2 ∧ c.2≤2)
    (cols : ∀ j<w, ∃ c∈s, c.1=(j:Int)) :
    ∃ z∈shapeOptions w k, s.Perm z := by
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
    exact ⟨[],by simp [shapeOptions],List.Perm.refl _⟩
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
    obtain ⟨q,hq,hqr⟩ := ih (k-z.length) r (nd.sublist List.filter_sublist) (by omega) hr rc
    refine ⟨z++q, ?_, p.symm.trans (hp.append hqr)⟩
    apply List.mem_flatMap.mpr
    refine ⟨z,hz,?_⟩
    simp only [show z.length+w≤k by omega,if_true]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩

#print axioms shapeOptions_complete
end RowParity
