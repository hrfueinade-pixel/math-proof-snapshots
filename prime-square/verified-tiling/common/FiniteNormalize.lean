import MixedBridge
import WidthSpread
namespace RowParity

def translateDown (k : Int) (c : ICell) : ICell := (c.1,c.2-k)

theorem translateDown_inj (k : Int) : ∀ ⦃a b : ICell⦄, translateDown k a = translateDown k b → a=b := by
  intro a b h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    exact he
  · have he := congrArg Prod.snd h
    simp [translateDown] at he
    omega

theorem minimum_y (s : List ICell) (nonempty : s ≠ []) :
    ∃ c∈s, ∀ a∈s, c.2≤a.2 := by
  induction s with
  | nil => contradiction
  | cons c s ih =>
    by_cases h : s=[]
    · subst s; exact ⟨c,by simp,by simp⟩
    · obtain ⟨a,ha,hmin⟩ := ih h
      by_cases hca : c.2≤a.2
      · refine ⟨c,by simp,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · omega
        · have hb' := hmin b hb
          omega
      · refine ⟨a,by simp [ha],?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · omega
        · exact hmin b hb

theorem translateDown_adj (k : Int) {a b : ICell} (h : IAdj a b) :
    IAdj (translateDown k a) (translateDown k b) := by
  simp only [IAdj,translateDown] at *
  omega

theorem translateDown_walk (k : Int) {s : List ICell} {a b : ICell}
    (w : IWalk s a b) :
    IWalk (s.map (translateDown k)) (translateDown k a) (translateDown k b) := by
  induction w with
  | nil a ha => exact IWalk.nil _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  | @cons a b c ha hb adj w ih =>
    exact IWalk.cons (List.mem_map.mpr ⟨a,ha,rfl⟩) (List.mem_map.mpr ⟨b,hb,rfl⟩)
      (translateDown_adj k adj) ih

theorem translateDown_conn (k : Int) {s : List ICell} (h : IConnected s) :
    IConnected (s.map (translateDown k)) := by
  intro a ha b hb
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
  exact translateDown_walk k (h a' ha' b' hb')

def FullPlacement.shiftSourceY (p : FullPlacement) (k : Int) : FullPlacement :=
  { p with axis := { p.axis with
      tx := p.axis.tx + (if p.swap then (if p.axis.flipX then -k else k) else 0)
      ty := p.axis.ty + (if p.swap then 0 else (if p.axis.flipY then -k else k)) } }

theorem shifted_act (p : FullPlacement) (k : Int) (c : ICell) :
    (p.shiftSourceY k).act (translateDown k c) = p.act c := by
  cases p with
  | mk swap axis =>
    cases axis with
    | mk fx fy tx ty =>
      cases swap <;> cases fx <;> cases fy <;>
        simp [FullPlacement.shiftSourceY,FullPlacement.act,AxisPlacement.act,AxisPlacement.row,
          translateDown] <;> omega

theorem shift_copies (s : List ICell) (k : Int) (p : FullPlacement) :
    (s.map (translateDown k)).map (p.shiftSourceY k).act = s.map p.act := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  exact shifted_act p k c

theorem normalize_width_two (n : Nat) (hn : 3≤n)
    (s : List ICell) (size : s.length=n) (nd : s.Nodup) (conn : IConnected s)
    (u v : ICell) (hu : u∈s) (hv : v∈s)
    (left : u.1=0) (right : v.1=(n-3:Nat))
    (bound : ∀ c∈s, 0≤c.1 ∧ c.1<(n-2:Nat)) :
    ∃ k : Int,
      let z := s.map (translateDown k)
      z.Nodup ∧ z.length=n ∧ IConnected z ∧
      (∀ c∈z, 0≤c.1 ∧ c.1<(n-2:Nat) ∧ 0≤c.2 ∧ c.2≤2) ∧
      (∀ j<n-2, ∃ c∈z, c.1=(j:Int)) ∧
      (∃ c∈z, c.2=0) := by
  have cols : ∀ j<n-2, ∃ c∈s, c.1=(j:Int) := by
    intro j hj
    obtain ⟨r,hr⟩ := iwalk_columns s u v (conn u hu v hv) (j:Int) (by omega) (by omega)
    exact ⟨(j,r),hr,rfl⟩
  obtain ⟨m,hm,hmin⟩ := minimum_y s (by intro h; simp [h] at hu)
  refine ⟨m.2, ?_, by simpa using size, translateDown_conn _ conn, ?_, ?_, ?_⟩
  · exact List.Pairwise.map (translateDown _) (fun _ _ h he => h (translateDown_inj _ he)) nd
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    have h := bound a ha
    have lo := hmin a ha
    have hi := connected_spread_budget s n (n-2) size conn cols a m ha hm
    simp only [translateDown]
    omega
  · intro j hj
    obtain ⟨a,ha,h⟩ := cols j hj
    exact ⟨translateDown m.2 a,List.mem_map.mpr ⟨a,ha,rfl⟩,h⟩
  · exact ⟨translateDown m.2 m,List.mem_map.mpr ⟨m,hm,rfl⟩,by simp [translateDown]⟩
#print axioms normalize_width_two
#print axioms shift_copies
end RowParity
