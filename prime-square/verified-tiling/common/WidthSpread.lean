import LongWidth
import AxisForce
namespace RowParity

theorem iwalk_vertical_cross (l : List ICell) (a b : ICell) (w : IWalk l a b)
    (j : Int) (lo : a.2≤j) (hi : j<b.2) :
    ∃ u∈l, ∃ v∈l, u.2=j ∧ v.2=j+1 ∧ u.1=v.1 := by
  induction w with
  | nil a hm => omega
  | @cons a b c ha hb adj w ih =>
    by_cases h : b.2≤j
    · exact ih h hi
    · unfold IAdj at adj
      rcases adj with ⟨hx,hy⟩|⟨hy,hx⟩
      · exact ⟨a,ha,b,hb,by omega,by omega,hx⟩
      · omega

theorem column_max (l : List ICell) (x : Int)
    (h : ∃ c∈l, c.1=x) : ∃ c∈l, c.1=x ∧ ∀ e∈l, e.1=x → e.2≤c.2 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    classical
    by_cases ht : ∃ c∈l, c.1=x
    · obtain ⟨c,hc,hcx,hmax⟩ := ih ht
      by_cases ha : a.1=x ∧ c.2<a.2
      · refine ⟨a,by simp,ha.1,?_⟩
        intro e he hx
        rcases List.mem_cons.mp he with rfl|he
        · omega
        · have hk := hmax e he hx
          omega
      · refine ⟨c,by simp [hc],hcx,?_⟩
        intro e he hx
        rcases List.mem_cons.mp he with rfl|he
        · omega
        · exact hmax e he hx
    · have ha : a.1=x := by
        obtain ⟨c,hc,hcx⟩ := h
        rcases List.mem_cons.mp hc with rfl|hc
        · exact hcx
        · exact False.elim (ht ⟨c,hc,hcx⟩)
      refine ⟨a,by simp,ha,?_⟩
      intro e he hx
      rcases List.mem_cons.mp he with rfl|he
      · omega
      · exact False.elim (ht ⟨e,he,hx⟩)

def hasAbove (s : List ICell) (c : ICell) : Bool := decide ((c.1,c.2+1)∈s)

theorem complementary_filter_lengths (l : List α) (p : α→Bool) :
    (l.filter p).length+(l.filter (fun a=> !(p a))).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons,List.filter_cons]
    cases h : p a <;> simp [h] <;> omega

/-- The height/width budget for a connected n-cell tile. If all columns
0..width−1 occur, vertical spread between any two members is at most
n−width. No spanning tree theorem is assumed: choose one top cell in
each column, and a distinct lower cell of a vertical edge for each
crossed row gap. These two witnesses lie in complementary lists. -/
theorem connected_spread_budget (s : List ICell) (n w : Nat)
    (size : s.length=n) (conn : IConnected s)
    (columns : ∀ x<w, ∃ c∈s, c.1=(x:Int))
    (a b : ICell) (ha : a∈s) (hb : b∈s) :
    a.2 ≤ b.2+(n-w:Int) := by
  let tops := s.filter (fun a => !(hasAbove s a))
  let others := s.filter (hasAbove s)
  have htop : w≤tops.length := by
    let tx := tops.map fun c => c.1.toNat
    have hcov : ∀ x∈List.range w, x∈tx := by
      intro x hx
      obtain ⟨c,hc,hcx,hmax⟩ := column_max s (x:Int) (columns x (List.mem_range.mp hx))
      have hn : (c.1,c.2+1)∉s := by
        intro h
        have he := hmax (c.1,c.2+1) h hcx
        simp only at he
        omega
      have hm : c∈tops := List.mem_filter.mpr ⟨hc,by simp [hasAbove,hn]⟩
      apply List.mem_map.mpr
      exact ⟨c,hm,by omega⟩
    have hl := AxisForce.cover_length (List.range w) tx List.nodup_range hcov
    simpa [tx] using hl
  have hsum := complementary_filter_lengths s (hasAbove s)
  change others.length+tops.length=s.length at hsum
  rw [size] at hsum
  by_cases hab : a.2≤b.2
  · omega
  · let D := (a.2-b.2).toNat
    let oy := others.map fun c => (c.2-b.2).toNat
    have hcov : ∀ j∈List.range D, j∈oy := by
      intro j hj
      have hj' := List.mem_range.mp hj
      have hlo : b.2≤b.2+(j:Int) := by omega
      have hhi : b.2+(j:Int)<a.2 := by dsimp [D] at hj'; omega
      obtain ⟨u,hu,v,hv,huy,hvy,hx⟩ :=
        iwalk_vertical_cross s b a (conn b hb a ha) (b.2+(j:Int)) hlo hhi
      have hva : (u.1,u.2+1)=v := by apply Prod.ext <;> omega
      have hm : u∈others := List.mem_filter.mpr ⟨hu,by simp [hasAbove,hva,hv]⟩
      exact List.mem_map.mpr ⟨u,hm,by omega⟩
    have hlen := AxisForce.cover_length (List.range D) oy List.nodup_range hcov
    have hother : D≤others.length := by simpa [oy] using hlen
    dsimp [D] at hother
    omega

theorem flat_profile_nodup (s : List ICell) (nd : s.Nodup)
    (nonneg : ∀ a∈s, 0≤a.1)
    (flat : ∀ a∈s, ∀ b∈s, a.2=b.2) :
    (s.map fun c => c.1.toNat).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons a s ih =>
    have hd := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      have na := nonneg a (by simp)
      have nb := nonneg b (by simp [hb])
      have hy := flat a (by simp) b (by simp [hb])
      have hx : a.1=b.1 := by simp only at he; omega
      have hEq : a=b := Prod.ext hx hy
      exact hd.1 (hEq ▸ hb)
    · exact ih hd.2 (fun b hb => nonneg b (by simp [hb]))
        (fun b hb c hc => flat b (by simp [hb]) c (by simp [hc]))

theorem nonflat_of_width (s : List ICell) (n w : Nat) (nd : s.Nodup)
    (len : s.length=n) (short : w<n)
    (bounds : ∀ c∈s, 0≤c.1 ∧ c.1<(w:Int)) :
    ∃ a∈s, ∃ b∈s, a.2≠b.2 := by
  classical
  by_cases h : ∃ a∈s, ∃ b∈s, a.2≠b.2
  · exact h
  · have hf : ∀ a∈s, ∀ b∈s, a.2=b.2 := by
      intro a ha b hb
      by_cases hEq : a.2=b.2
      · exact hEq
      · exact False.elim (h ⟨a,ha,b,hb,hEq⟩)
    have nd' := flat_profile_nodup s nd (fun a ha => (bounds a ha).1) hf
    have hc : ∀ x∈s.map (fun a=>a.1.toNat), x∈List.range w := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      have hb := bounds a ha
      apply List.mem_range.mpr
      omega
    have hh := AxisForce.cover_length _ _ nd' hc
    simp [len] at hh
    omega

#print axioms nonflat_of_width
#print axioms connected_spread_budget
end RowParity
