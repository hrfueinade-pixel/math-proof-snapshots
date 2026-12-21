import ConnectedCuts
namespace RowParity

theorem cover_length_cells (a b : List ICell) (na : a.Nodup) (nb : b.Nodup)
    (cov : ∀ c∈a,c∈b) : a.length≤b.length := by
  let f := b.filter (fun c=>decide (c∈a))
  have pp : a.Perm f := by
    apply perm_of_same_mem _ _ na (nb.sublist List.filter_sublist)
    intro c
    simp only [f,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h=>⟨cov c h,h⟩,fun h=>h.2⟩
  rw [pp.length_eq]
  exact List.Sublist.length_le List.filter_sublist

def reachGrow (s r : List ICell) : List ICell :=
  s.filter (fun v => decide (v∈r) || r.any (fun u => edgeB u v))

theorem reachGrow_mem (s r : List ICell) {v : ICell} (hv : v∈s) (hr : v∈r) :
    v∈reachGrow s r := List.mem_filter.mpr ⟨hv,by simp [hr]⟩

theorem reachGrow_strict (s r : List ICell) (conn : IConnected s)
    (rs : ∀ a∈r,a∈s) (sn : s.Nodup) (rn : r.Nodup) (rsome : ∃ a,a∈r)
    (missing : ∃ b∈s,b∉r) :
    r.length < (reachGrow s r).length := by
  obtain ⟨a,ha⟩ := rsome
  obtain ⟨b,hb,hbr⟩ := missing
  obtain ⟨u,hu,v,hv,hvr,he⟩ := walk_exit (conn a (rs a ha) b hb) ha hbr
  have hg : v∈reachGrow s r := by
    apply List.mem_filter.mpr
    refine ⟨hv,?_⟩
    have hex : r.any (fun u=>edgeB u v)=true := List.any_eq_true.mpr ⟨u,hu,(edgeB_true u v).mpr he⟩
    rw [hex]
    simp
  have cov : ∀ a∈v::r,a∈reachGrow s r := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hg
    · exact reachGrow_mem s r (rs a ha) ha
  have hl := cover_length_cells (v::r) (reachGrow s r) (List.nodup_cons.mpr ⟨hvr,rn⟩) (sn.sublist List.filter_sublist) cov
  simp at hl
  omega

def reached (s : List ICell) : Nat → List ICell
  | 0 => s.take 1
  | k+1 => reachGrow s (reached s k)

theorem reached_subset (s : List ICell) (k : Nat) : ∀ a∈reached s k,a∈s := by
  cases k with
  | zero => exact fun a h => List.mem_of_mem_take h
  | succ k => exact fun a h => (List.mem_filter.mp h).1

theorem reached_nodup (s : List ICell) (nd : s.Nodup) (k : Nat) : (reached s k).Nodup := by
  cases k with
  | zero => exact nd.sublist (List.take_sublist 1 s)
  | succ k => exact nd.sublist List.filter_sublist

theorem reached_mono (s : List ICell) (k : Nat) :
    ∀ a∈reached s k,a∈reached s (k+1) := by
  intro a ha
  exact reachGrow_mem s (reached s k) (reached_subset s k a ha) ha

theorem reached_nonempty (s : List ICell) (ne : s≠[]) (k : Nat) :
    ∃ a,a∈reached s k := by
  induction k with
  | zero =>
    cases s with
    | nil => contradiction
    | cons a l => exact ⟨a,by simp [reached]⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨a,reached_mono s k a ha⟩

theorem reached_complete (s : List ICell) (nd : s.Nodup) (conn : IConnected s)
    (k : Nat) : s.length≤k+1 → ∀ a∈s,a∈reached s k := by
  have step : ∀ j, (¬∀ a∈s,a∈reached s j) → j+1≤(reached s j).length := by
    intro j
    induction j with
    | zero =>
      intro hm
      have hne : s≠[] := by intro h; subst s; simp at hm
      cases s with
      | nil => contradiction
      | cons a l => simp [reached]
    | succ j ih =>
      intro hm
      have hn : ¬∀ a∈s,a∈reached s j := fun h=>hm (fun a ha=>reached_mono s j a (h a ha))
      have hlen := ih hn
      have hex : ∃ b∈s,b∉reached s j := by
        classical
        by_cases h : ∃ b∈s,b∉reached s j
        · exact h
        · exact False.elim (hn (fun b hb=>by
            by_cases hr : b∈reached s j
            · exact hr
            · exact False.elim (h ⟨b,hb,hr⟩)))
      have hne : s≠[] := by intro h; subst s; simp at hn
      have hs := reachGrow_strict s (reached s j) conn (reached_subset s j) nd
        (reached_nodup s nd j) (reached_nonempty s hne j) hex
      change (reached s j).length<(reached s (j+1)).length at hs
      omega
  intro hk
  classical
  by_cases h : ∀ a∈s,a∈reached s k
  · exact h
  · have hlen:=step k h
    have hex : ∃ b∈s,b∉reached s k := by
      by_cases h' : ∃ b∈s,b∉reached s k
      · exact h'
      · exact False.elim (h (fun b hb=>by
          by_cases hr : b∈reached s k
          · exact hr
          · exact False.elim (h' ⟨b,hb,hr⟩)))
    obtain ⟨b,hb,hbr⟩:=hex
    have cov : ∀ a∈b::reached s k,a∈s := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hb
      · exact reached_subset s k a ha
    have hbound:=cover_length_cells (b::reached s k) s
      (List.nodup_cons.mpr ⟨hbr,reached_nodup s nd k⟩) nd cov
    simp at hbound
    omega

def connectedReach (s : List ICell) : Bool :=
  s.all (fun a=>decide (a∈reached s s.length))

theorem connectedReach_complete (s : List ICell) (nd : s.Nodup) (conn : IConnected s) :
    connectedReach s=true :=
  List.all_eq_true.mpr (fun a ha=>decide_eq_true (reached_complete s nd conn s.length (by omega) a ha))

def shapesFast (n : Nat) : List (List ICell) :=
  (shapeOptions (n-2) n).filter (fun s=> s.any (fun c=>decide (c.2=0)) && connectedReach s)

theorem shapesFast_complete (n : Nat) (s : List ICell) (nd : s.Nodup) (size : s.length=n)
    (conn : IConnected s)
    (bounds : ∀ c∈s,0≤c.1 ∧ c.1<((n-2:Nat):Int) ∧ 0≤c.2 ∧ c.2≤2)
    (cols : ∀ j<n-2, ∃ c∈s,c.1=(j:Int))
    (zeroY : ∃ c∈s,c.2=0) :
    ∃ z∈shapesFast n,s.Perm z := by
  obtain ⟨z,hz,p⟩ := shapeOptions_complete (n-2) n s nd size bounds cols
  obtain ⟨c,hc,cy⟩ := zeroY
  have hc' : z.any (fun c=>decide (c.2=0))=true := List.any_eq_true.mpr ⟨c,p.mem_iff.mp hc,by simp [cy]⟩
  refine ⟨z,List.mem_filter.mpr ⟨hz,?_⟩,p⟩
  rw [hc',connectedReach_complete z (p.nodup nd) (iconn_perm p conn)]
  rfl

#print axioms shapesFast_complete
end RowParity
