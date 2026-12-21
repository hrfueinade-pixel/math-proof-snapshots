import Ku

namespace KuUniform
open Ku

def y₀ (m x : Nat) : Nat :=
  if x < m then (if x = 0 then 3*m-1 else 2*x-1) else 2*x

def y₁ (m x : Nat) : Nat :=
  if x < m then 2*x+2 else 2*x+1

def point (m x y : Nat) : Nat × Nat := (x, y % (3*m))

def first (m x : Nat) : Nat × Nat := point m x (y₀ m x)
def second (m x : Nat) : Nat × Nat := point m x (y₁ m x)

def board (m : Nat) : Board :=
  (((List.range (3*m)).map (first m)) ++
  ((List.range (3*m)).map (second m))) ++ [(3*m-1,0),(m,2*m-1)]

theorem board_length (m : Nat) : (board m).length = 2*(3*m)+2 := by
  simp [board] <;> omega

theorem first_mem {m x : Nat} (hx : x < 3*m) : first m x ∈ board m := by
  have h : first m x ∈ (List.range (3*m)).map (first m) :=
    List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩
  simp [board, h]

theorem second_mem {m x : Nat} (hx : x < 3*m) : second m x ∈ board m := by
  have h : second m x ∈ (List.range (3*m)).map (second m) :=
    List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩
  simp [board, h]

private theorem mod_shift (a k : Nat) : (a+k)%k = a%k := by simp

private theorem plus_point {m x y : Nat} (_hx : x < 3*m) :
    P (3*m) (point m x y) = (x+y)%(3*m) := by
  change (x%(3*m)+(y%(3*m))%(3*m))%(3*m) = (x+y)%(3*m)
  rw [Nat.mod_mod, ← Nat.add_mod]

/-- The positive-slope sums: two witnesses for each individual residue.
    Residues 0,1 use the last two blocks; residue 2 uses the first block. -/
theorem positive_witnesses {m i : Nat} (hm : 2 ≤ m) (hi : i < 3*m) :
    ∃ a ∈ board m, ∃ b ∈ board m, a ≠ b ∧ P (3*m) a = i ∧ P (3*m) b = i := by
  let j := i / 3
  have hi3 : 3*j + i%3 = i := by dsimp [j]; omega
  have hj : j < m := by omega
  have hmj : m+j < 3*m := by omega
  have h2mj : 2*m+j < 3*m := by omega
  by_cases h₀ : i % 3 = 0
  · refine ⟨first m (m+j), first_mem hmj, first m (2*m+j), first_mem h2mj, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Prod.fst h
      change m+j = 2*m+j at this
      omega
    · rw [first, plus_point hmj, y₀, if_neg (by omega : ¬ m+j < m)]
      rw [show m+j+2*(m+j) = i+3*m by omega, mod_shift, Nat.mod_eq_of_lt hi]
    · rw [first, plus_point h2mj, y₀, if_neg (by omega : ¬ 2*m+j < m)]
      rw [show 2*m+j+2*(2*m+j) = i+3*m+3*m by omega, mod_shift, mod_shift, Nat.mod_eq_of_lt hi]
  · by_cases h₁ : i % 3 = 1
    · refine ⟨second m (m+j), second_mem hmj, second m (2*m+j), second_mem h2mj, ?_, ?_, ?_⟩
      · intro h
        have := congrArg Prod.fst h
        change m+j = 2*m+j at this
        omega
      · rw [second, plus_point hmj, y₁, if_neg (by omega : ¬ m+j < m)]
        rw [show m+j+(2*(m+j)+1) = i+3*m by omega, mod_shift, Nat.mod_eq_of_lt hi]
      · rw [second, plus_point h2mj, y₁, if_neg (by omega : ¬ 2*m+j < m)]
        rw [show 2*m+j+(2*(2*m+j)+1) = i+3*m+3*m by omega, mod_shift, mod_shift, Nat.mod_eq_of_lt hi]
    · have h₂ : i = 3*j+2 := by omega
      by_cases hlast : j+1 = m
      · refine ⟨first m 0, first_mem (by omega), second m j, second_mem (by omega), ?_, ?_, ?_⟩
        · intro h
          have := congrArg Prod.fst h
          change 0 = j at this
          omega
        · rw [first, plus_point (by omega : 0 < 3*m), y₀]
          simp only [if_pos (by omega : 0 < m), if_true, Nat.zero_add]
          rw [show 3*m-1 = i by omega, Nat.mod_eq_of_lt hi]
        · rw [second, plus_point (by omega : j < 3*m), y₁, if_pos hj]
          rw [show j+(2*j+2)=i by omega, Nat.mod_eq_of_lt hi]
      · have hn : j+1 < m := by omega
        have hc : 0 < j+1 := by omega
        refine ⟨first m (j+1), first_mem (by omega), second m j, second_mem (by omega), ?_, ?_, ?_⟩
        · intro h
          have := congrArg Prod.fst h
          change j+1 = j at this
          omega
        · rw [first, plus_point (by omega : j+1 < 3*m), y₀, if_pos hn, if_neg (by omega : ¬ j+1 = 0)]
          rw [show j+1+(2*(j+1)-1)=i by omega, Nat.mod_eq_of_lt hi]
        · rw [second, plus_point (by omega : j < 3*m), y₁, if_pos hj]
          rw [show j+(2*j+2)=i by omega, Nat.mod_eq_of_lt hi]


private theorem B₀ (m : Nat) : (3*m-1,0) ∈ board m := by simp [board]
private theorem B₁ (m : Nat) : (m,2*m-1) ∈ board m := by simp [board]

private theorem yFirst (m x : Nat) : Y (3*m) (first m x) = y₀ m x % (3*m) := by
  simp [Y, first, point]

private theorem ySecond (m x : Nat) : Y (3*m) (second m x) = y₁ m x % (3*m) := by
  simp [Y, second, point]

private theorem y_raw {m z : Nat} (hm : 2 ≤ m) (hz : z < 6*m) :
    ∃ a ∈ board m, Y (3*m) a = z%(3*m) ∧
      (if z=0 then a.1 = 3*m-1 else if z<2*m then a.1 ≤ m else a.1 = z/2) := by
  by_cases h0 : z=0
  · subst z
    exact ⟨_, B₀ m, rfl, by simp⟩
  have h0' : 0 < z := by omega
  by_cases hlow : z < 2*m
  · by_cases hend : z = 2*m-1
    · subst z
      exact ⟨_, B₁ m, rfl, by simp [if_neg (by omega : 2*m-1 ≠ 0), hlow]⟩
    · by_cases heven : z%2 = 0
      · let x := (z-2)/2
        have hx : x < m ∧ 2*x+2=z := by dsimp [x]; omega
        refine ⟨_, second_mem (by omega : x < 3*m), ?_, ?_⟩
        · rw [ySecond, y₁, if_pos hx.1, hx.2]
        · simp [if_neg h0, if_pos hlow, second, point]; omega
      · let x := (z+1)/2
        have hx : x < m ∧ x ≠ 0 ∧ 2*x-1=z := by dsimp [x]; omega
        refine ⟨_, first_mem (by omega : x < 3*m), ?_, ?_⟩
        · rw [yFirst, y₀, if_pos hx.1, if_neg hx.2.1, hx.2.2]
        · simp [if_neg h0, if_pos hlow, first, point]; omega
  · let x := z/2
    have hx : m ≤ x ∧ x < 3*m := by dsimp [x]; omega
    by_cases heven : z%2 = 0
    · refine ⟨_, first_mem hx.2, ?_, ?_⟩
      · rw [yFirst, y₀, if_neg (by omega : ¬x < m)]
        rw [show 2*x = z by dsimp [x]; omega]
      · simp [if_neg h0, if_neg hlow, first, point, x]
    · refine ⟨_, second_mem hx.2, ?_, ?_⟩
      · rw [ySecond, y₁, if_neg (by omega : ¬x < m)]
        rw [show 2*x + 1 = z by dsimp [x]; omega]
      · simp [if_neg h0, if_neg hlow, second, point, x]

theorem column_witnesses {m i : Nat} (hm : 2 ≤ m) (hi : i < 3*m) :
    ∃ a ∈ board m, ∃ b ∈ board m, a ≠ b ∧ Y (3*m) a = i ∧ Y (3*m) b = i := by
  obtain ⟨a,ha,hy,hr⟩ := y_raw hm (by omega : i < 6*m)
  obtain ⟨b,hb,hy',hr'⟩ := y_raw hm (by omega : i+3*m < 6*m)
  rw [Nat.mod_eq_of_lt hi] at hy
  rw [mod_shift, Nat.mod_eq_of_lt hi] at hy'
  simp only [if_neg (by omega : i+3*m ≠ 0), if_neg (by omega : ¬ i+3*m < 2*m)] at hr'
  refine ⟨a,ha,b,hb,?_,hy,hy'⟩
  intro h
  have hh := congrArg Prod.fst h
  by_cases h0 : i=0
  · simp only [if_pos h0] at hr; omega
  · by_cases hl : i < 2*m
    · simp only [if_neg h0, if_pos hl] at hr; omega
    · simp only [if_neg h0, if_neg hl] at hr; omega

private theorem minus_point {m x w : Nat} (hx : x < 3*m) (hw : w < 3*m) :
    D (3*m) (point m x (x+w)) = (3*m-w)%(3*m) := by
  change (x%(3*m)+3*m-((x+w)%(3*m))%(3*m))%(3*m) = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_mod]
  by_cases h : x+w < 3*m
  · rw [Nat.mod_eq_of_lt h, show x+3*m-(x+w)=3*m-w by omega]
  · have hr : x+w-3*m < 3*m := by omega
    have he : (x+w)%(3*m) = x+w-3*m := by
      calc
        (x+w)%(3*m) = ((x+w-3*m)+3*m)%(3*m) :=
          congrArg (fun q => q % (3*m)) (by omega)
        _ = x+w-3*m := by rw [mod_shift, Nat.mod_eq_of_lt hr]
    rw [he, show x+3*m-(x+w-3*m)=(3*m-w)+3*m by omega, mod_shift]

private theorem minus_raw {m w : Nat} (hm : 2 ≤ m) (hw : w < 3*m) :
    ∃ a ∈ board m, ∃ b ∈ board m, a ≠ b ∧
      D (3*m) a = (3*m-w)%(3*m) ∧ D (3*m) b = (3*m-w)%(3*m) := by
  obtain ⟨a,ha,hA,sA⟩ : ∃ a ∈ board m, D (3*m) a = (3*m-w)%(3*m) ∧
      a.1 = (if w < m then
        if w=m-1 then m else w+1
        else w) := by
    by_cases h : w < m
    · by_cases e : w=m-1
      · refine ⟨_, B₁ m, ?_, by simp [if_pos h, if_pos e]⟩
        have hh : m+w < 3*m := by omega
        have hh' : (m,2*m-1) = point m m (m+w) := by
          simp [point, Nat.mod_eq_of_lt hh] <;> omega
        rw [hh']
        exact minus_point (by omega) hw
      · have hz : ¬ w+1=0 := by omega
        have hl : w+1<m := by omega
        refine ⟨_, first_mem (by omega : w+1<3*m), ?_, by simp [if_pos h, if_neg e, first,point]⟩
        rw [first, y₀, if_pos hl, if_neg hz, show 2*(w+1)-1 = (w+1)+w by omega]
        exact minus_point (by omega) hw
    · refine ⟨_, first_mem hw, ?_, by simp [if_neg h, first,point]⟩
      rw [first, y₀, if_neg h, show 2*w=w+w by omega]
      exact minus_point hw hw
  obtain ⟨b,hb,hB,sB⟩ : ∃ b ∈ board m, D (3*m) b = (3*m-w)%(3*m) ∧
      b.1 = (if w≤1 then 3*m-1 else if w≤m+1 then w-2 else w-1) := by
    by_cases hz : w=0
    · subst w
      have hx : 3*m-1 < 3*m := by omega
      have h : ¬3*m-1<m := by omega
      refine ⟨_, second_mem hx, ?_, by simp [second,point]⟩
      rw [second,y₁,if_neg h, show 2*(3*m-1)+1=(3*m-1)+3*m by omega]
      simp only [point, mod_shift]
      simpa only [point, Nat.add_zero] using minus_point hx hw
    · by_cases ho : w=1
      · subst w
        refine ⟨_, B₀ m, ?_, by simp⟩
        have hh : (3*m-1,0) = point m (3*m-1) (3*m-1+1) := by
          simp [point, show 3*m-1+1=3*m by omega]
        rw [hh]
        exact minus_point (by omega) hw
      · have ht : ¬w≤1 := by omega
        by_cases hl : w≤m+1
        · have hr : w-2<m := by omega
          refine ⟨_, second_mem (by omega : w-2<3*m), ?_, by simp [if_neg ht, if_pos hl, second,point]⟩
          rw [second,y₁,if_pos hr, show 2*(w-2)+2=(w-2)+w by omega]
          exact minus_point (by omega) hw
        · have hr : ¬w-1<m := by omega
          refine ⟨_, second_mem (by omega : w-1<3*m), ?_, by simp [if_neg ht, if_neg hl, second,point]⟩
          rw [second,y₁,if_neg hr, show 2*(w-1)+1=(w-1)+w by omega]
          exact minus_point (by omega) hw
  refine ⟨a,ha,b,hb,?_,hA,hB⟩
  intro h
  have hh := congrArg Prod.fst h
  split at sA <;> split at sB <;> (try split at sA) <;> (try split at sB) <;> omega

theorem other_witnesses {m i : Nat} (hm : 2 ≤ m) (hi : i < 3*m) :
    ∃ a ∈ board m, ∃ b ∈ board m, a ≠ b ∧ D (3*m) a = i ∧ D (3*m) b = i := by
  by_cases h : i=0
  · subst i
    simpa using minus_raw hm (by omega : 0 < 3*m)
  · have hw : 3*m-i<3*m := by omega
    have he : (3*m-(3*m-i))%(3*m)=i := by
      rw [show 3*m-(3*m-i)=i by omega, Nat.mod_eq_of_lt hi]
    simpa only [he] using minus_raw hm hw

private theorem mod_reduced_once {z k : Nat} (h₁ : k ≤ z) (h₂ : z < 2*k) :
    z % k = z-k := by
  calc
    z%k = (z-k+k)%k := congrArg (fun q => q % k) (by omega)
    _ = z-k := by rw [mod_shift, Nat.mod_eq_of_lt (by omega)]

private theorem row_unequal {m x : Nat} (hm : 2 ≤ m) (hx : x < 3*m) :
    first m x ≠ second m x := by
  intro h
  have he := congrArg Prod.snd h
  change (y₀ m x)%(3*m) = (y₁ m x)%(3*m) at he
  by_cases hl : x < m
  · rw [y₀, y₁, if_pos hl, if_pos hl] at he
    by_cases hz : x=0
    · rw [if_pos hz] at he
      rw [Nat.mod_eq_of_lt (by omega : 3*m-1 < 3*m),
        Nat.mod_eq_of_lt (by omega : 2*x+2 < 3*m)] at he
      omega
    · rw [if_neg hz, Nat.mod_eq_of_lt (by omega : 2*x-1 < 3*m),
        Nat.mod_eq_of_lt (by omega : 2*x+2 < 3*m)] at he
      omega
  · rw [y₀, y₁, if_neg hl, if_neg hl] at he
    by_cases hlarge : 3*m≤2*x
    · rw [mod_reduced_once hlarge (by omega),
        mod_reduced_once (by omega : 3*m≤2*x+1) (by omega)] at he
      omega
    · rw [Nat.mod_eq_of_lt (by omega : 2*x < 3*m)] at he
      by_cases hborder : 3*m ≤ 2*x+1
      · rw [mod_reduced_once hborder (by omega)] at he
        omega
      · rw [Nat.mod_eq_of_lt (by omega : 2*x+1<3*m)] at he
        omega

theorem row_witnesses {m i : Nat} (hm : 2 ≤ m) (hi : i < 3*m) :
    ∃ a ∈ board m, ∃ b ∈ board m, a ≠ b ∧ X (3*m) a = i ∧ X (3*m) b = i := by
  refine ⟨first m i, first_mem hi, second m i, second_mem hi, row_unequal hm hi, ?_, ?_⟩
  · exact Nat.mod_eq_of_lt hi
  · exact Nat.mod_eq_of_lt hi

private theorem count_two (A : Board) (f : Nat × Nat → Nat) (i : Nat)
    (a b : Nat × Nat) (h : a≠b) (fa : f a = i) (fb : f b = i)
    (ma : a ∈ A) (mb : b ∈ A) : 2 ≤ count A f i := by
  induction A with
  | nil => simp at ma
  | cons p l ih =>
    change 2 ≤ (f p :: l.map f).count i
    rcases List.mem_cons.mp ma with ha | ha
    · subst p
      have hb : b ∈ l := (List.mem_cons.mp mb).resolve_left (Ne.symm h)
      have hc : 0 < (l.map f).count i :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨b,hb,fb⟩)
      rw [fa, List.count_cons_self]
      omega
    · rcases List.mem_cons.mp mb with hb | hb
      · subst p
        have hc : 0 < (l.map f).count i :=
          List.count_pos_iff.mpr (List.mem_map.mpr ⟨a,ha,fa⟩)
        rw [fb, List.count_cons_self]
        omega
      · have hc := ih ha hb
        unfold count at hc
        by_cases hh : f p=i
        · rw [hh, List.count_cons_self]; omega
        · rw [List.count_cons_of_ne hh]; exact hc

theorem board_covers {m : Nat} (hm : 2 ≤ m) : Covers (3*m) (board m) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
  · obtain ⟨a,ha,b,hb,hab,fa,fb⟩ := row_witnesses hm hi
    exact count_two _ _ _ a b hab fa fb ha hb
  · obtain ⟨a,ha,b,hb,hab,fa,fb⟩ := column_witnesses hm hi
    exact count_two _ _ _ a b hab fa fb ha hb
  · obtain ⟨a,ha,b,hb,hab,fa,fb⟩ := positive_witnesses hm hi
    exact count_two _ _ _ a b hab fa fb ha hb
  · obtain ⟨a,ha,b,hb,hab,fa,fb⟩ := other_witnesses hm hi
    exact count_two _ _ _ a b hab fa fb ha hb


private theorem base_not_extra {m x : Nat} (hm : 2 ≤ m) (s : Bool) :
    (if s then first m x else second m x) ≠ (3*m-1,0) ∧
    (if s then first m x else second m x) ≠ (m,2*m-1) := by
  have hf : (if s then first m x else second m x).1 = x := by
    cases s <;> rfl
  constructor
  · intro h
    have hx : x=3*m-1 := hf.symm.trans (congrArg Prod.fst h)
    subst x
    have hsecond := congrArg Prod.snd h
    have hn : ¬ 3*m-1<m := by omega
    by_cases hs : s=true
    · simp only [if_pos hs, first, point] at hsecond
      rw [y₀, if_neg hn, mod_reduced_once (by omega) (by omega)] at hsecond
      omega
    · simp only [if_neg hs, second, point] at hsecond
      rw [y₁, if_neg hn, mod_reduced_once (by omega) (by omega)] at hsecond
      omega
  · intro h
    have hx : x=m := hf.symm.trans (congrArg Prod.fst h)
    subst x
    have hsecond := congrArg Prod.snd h
    by_cases hs : s=true
    · simp only [if_pos hs, first, point] at hsecond
      rw [y₀, if_neg (Nat.lt_irrefl _), Nat.mod_eq_of_lt (by omega)] at hsecond
      omega
    · simp only [if_neg hs, second, point] at hsecond
      rw [y₁, if_neg (Nat.lt_irrefl _), Nat.mod_eq_of_lt (by omega)] at hsecond
      omega

theorem board_nodup {m : Nat} (hm : 2≤m) : (board m).Nodup := by
  unfold List.Nodup board
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [List.pairwise_map]
    exact List.nodup_range.imp (fun h e => h (congrArg Prod.fst e))
  · rw [List.pairwise_map]
    exact List.nodup_range.imp (fun h e => h (congrArg Prod.fst e))
  · intro a ha b hb h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have hxy : x=y := congrArg Prod.fst h
    subst y
    exact row_unequal hm (List.mem_range.mp hx) h
  · rw [List.pairwise_cons]
    constructor
    · intro b hb h
      have hb' := List.mem_singleton.mp hb
      have hxy : 3*m-1=m := congrArg Prod.fst (h.trans hb')
      omega
    · simp
  · intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      rcases List.mem_cons.mp hb with rfl | hx
      · simpa using (base_not_extra (x:=x) hm true).1
      · have he := List.mem_singleton.mp hx
        subst b
        simpa using (base_not_extra (x:=x) hm true).2
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      rcases List.mem_cons.mp hb with rfl | hx
      · simpa using (base_not_extra (x:=x) hm false).1
      · have he := List.mem_singleton.mp hx
        subst b
        simpa using (base_not_extra (x:=x) hm false).2

theorem board_bounds {m : Nat} (hm : 2≤m) :
    ∀ p ∈ board m, p.1 < 3*m ∧ p.2 < 3*m := by
  intro p hp
  rw [board, List.mem_append, List.mem_append] at hp
  rcases hp with (h | h) | h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨List.mem_range.mp hx,Nat.mod_lt _ (by omega)⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨List.mem_range.mp hx,Nat.mod_lt _ (by omega)⟩
  · rcases List.mem_cons.mp h with rfl | h
    · change 3*m-1<3*m ∧ 0<3*m; omega
    · have he := List.mem_singleton.mp h
      subst p
      change m<3*m ∧ 2*m-1<3*m; omega

theorem uniform_minimum (m : Nat) (hm : 0<m) :
    (∀ A, Covers (3*m) A → 2*(3*m)+2 ≤ A.length) ∧
    (∃ A, A.Nodup ∧ (∀ p ∈ A, p.1 < 3*m ∧ p.2 < 3*m) ∧
      A.length = 2*(3*m)+2 ∧ Covers (3*m) A) := by
  refine ⟨lower _ (by omega) ⟨m,rfl⟩,?_⟩
  by_cases h : m=1
  · subst m
    let A : Board := [(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
    have small (u : Nat × Nat → Nat) (hu : ∀ j : Fin 3, 2 ≤ count A u j.val) :
        ∀ i, i < 3 → 2 ≤ count A u i := fun i hi => hu ⟨i,hi⟩
    exact ⟨A, by decide, by decide, rfl, small (X 3) (by decide),
      small (Y 3) (by decide), small (P 3) (by decide), small (D 3) (by decide)⟩
  · have hh : 2≤m := by omega
    exact ⟨board m,board_nodup hh,board_bounds hh,board_length m,board_covers hh⟩

#print axioms KuUniform.uniform_minimum
end KuUniform
