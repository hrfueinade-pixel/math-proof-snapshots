import FiniteShapes
namespace RowParity

def edgeB (a b : ICell) : Bool := @decide (IAdj a b) (by unfold IAdj; infer_instance)
theorem edgeB_true (a b : ICell) : edgeB a b=true ↔ IAdj a b := by
  unfold edgeB
  exact Iff.of_eq (@decide_eq_true_eq (IAdj a b) (by unfold IAdj; infer_instance))

theorem mem_subsets_sublist {α : Type} (s t : List α) (h : t∈subsets s) : t.Sublist s := by
  induction s generalizing t with
  | nil => simp [subsets] at h; subst t; exact List.Sublist.slnil
  | cons a l ih =>
    simp only [subsets,List.mem_append,List.mem_map] at h
    rcases h with h|⟨q,h,rfl⟩
    · exact List.Sublist.cons a (ih t h)
    · exact List.Sublist.cons₂ a (ih q h)

theorem walk_exit {s cut : List ICell} {a b : ICell} (w : IWalk s a b)
    (ha : a∈cut) (hb : b∉cut) :
    ∃ u∈cut, ∃ v∈s, v∉cut ∧ IAdj u v := by
  induction w with
  | nil a _ => contradiction
  | @cons a c b ham hcm adj w ih =>
    by_cases hc : c∈cut
    · exact ih hc hb
    · exact ⟨a,ha,c,hcm,hc,adj⟩

def cutOK (s cut : List ICell) : Bool :=
  cut.isEmpty || s.all (fun v => decide (v∈cut)) ||
    cut.any (fun u => s.any (fun v => decide (v∉cut) && edgeB u v))

theorem cutOK_true (s cut : List ICell) (conn : IConnected s)
    (sub : cut.Sublist s) : cutOK s cut=true := by
  by_cases h : cut=[]
  · simp [cutOK,h]
  · by_cases hfull : ∀ v∈s,v∈cut
    · have hall : s.all (fun v=>decide (v∈cut))=true :=
        List.all_eq_true.mpr (fun v hv=>decide_eq_true (hfull v hv))
      simp [cutOK,hall]
    · have hex : ∃ v∈s,v∉cut := by
        classical
        by_cases hn : ∃ v∈s,v∉cut
        · exact hn
        · exact False.elim (hfull (fun v hv => by
            by_cases hnc : v∈cut
            · exact hnc
            · exact False.elim (hn ⟨v,hv,hnc⟩)))
      obtain ⟨b,hb,hbc⟩ := hex
      have ha : ∃ a,a∈cut := by cases cut with
        | nil => contradiction
        | cons a l => exact ⟨a,by simp⟩
      obtain ⟨a,ha⟩ := ha
      obtain ⟨u,hu,v,hv,hvc,he⟩ := walk_exit (conn a (sub.subset ha) b hb) ha hbc
      have hc : cut.any (fun u=>s.any (fun v=>decide (v∉cut) && edgeB u v))=true := by
        apply List.any_eq_true.mpr
        refine ⟨u,hu,List.any_eq_true.mpr ⟨v,hv,?_⟩⟩
        rw [show decide (v∉cut)=true from decide_eq_true hvc, (edgeB_true u v).mpr he]
        rfl
      unfold cutOK
      rw [hc]
      simp

def connectedCuts (s : List ICell) : Bool := (subsets s).all (cutOK s)

theorem connectedCuts_complete (s : List ICell) (h : IConnected s) :
    connectedCuts s=true := by
  apply List.all_eq_true.mpr
  intro cut hcut
  exact cutOK_true s cut h (mem_subsets_sublist s cut hcut)

theorem iwalk_perm {s t : List ICell} {a b : ICell} (p : s.Perm t) (w : IWalk s a b) :
    IWalk t a b := by
  induction w with
  | nil a ha => exact IWalk.nil a (p.mem_iff.mp ha)
  | cons ha hb e w ih => exact IWalk.cons (p.mem_iff.mp ha) (p.mem_iff.mp hb) e ih

theorem iconn_perm {s t : List ICell} (p : s.Perm t) (c : IConnected s) : IConnected t := by
  intro a ha b hb
  exact iwalk_perm p (c a (p.mem_iff.mpr ha) b (p.mem_iff.mpr hb))

def shapes (n : Nat) : List (List ICell) :=
  (shapeOptions (n-2) n).filter (fun s=> s.any (fun c=>decide (c.2=0)) && connectedCuts s)

theorem shapes_complete (n : Nat) (s : List ICell) (nd : s.Nodup) (size : s.length=n)
    (conn : IConnected s)
    (bounds : ∀ c∈s,0≤c.1 ∧ c.1<((n-2:Nat):Int) ∧ 0≤c.2 ∧ c.2≤2)
    (cols : ∀ j<n-2, ∃ c∈s,c.1=(j:Int))
    (zeroY : ∃ c∈s,c.2=0) :
    ∃ z∈shapes n,s.Perm z := by
  obtain ⟨z,hz,p⟩ := shapeOptions_complete (n-2) n s nd size bounds cols
  obtain ⟨c,hc,cy⟩ := zeroY
  have hc' : z.any (fun c=>decide (c.2=0))=true := List.any_eq_true.mpr ⟨c,p.mem_iff.mp hc,by simp [cy]⟩
  refine ⟨z,List.mem_filter.mpr ⟨hz,?_⟩,p⟩
  rw [hc',connectedCuts_complete z (iconn_perm p conn)]
  rfl

#print axioms shapes_complete
end RowParity
