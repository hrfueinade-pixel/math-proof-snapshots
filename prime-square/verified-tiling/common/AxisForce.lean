import Std.Tactic
namespace AxisForce
abbrev Cell := Nat × Nat

def hits (p : α → Bool) : List α → Nat
  | [] => 0
  | a::l => (if p a then 1 else 0) + hits p l
theorem hits_append (p : α → Bool) (l r : List α) :
    hits p (l ++ r) = hits p l + hits p r := by
  induction l with
  | nil => simp [hits]
  | cons a l ih => simp [hits,ih,Nat.add_assoc]
theorem hits_map (p : β → Bool) (f : α → β) (l : List α) :
    hits p (l.map f) = hits (fun a => p (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits,ih]
theorem hits_perm (p : α → Bool) {a b : List α} (h : a.Perm b) :
    hits p a = hits p b := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [hits,ih]
  | swap x y l => simp only [hits]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2
theorem hits_congr (p q : α → Bool) (l : List α)
    (h : ∀ a ∈ l, p a=q a) : hits p l=hits q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp [hits,ha,hl]
theorem hits_true (l : List α) : hits (fun _ => true) l=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits,ih]; omega
theorem hits_false (l : List α) : hits (fun _ => false) l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hits,ih]
def eqAt (x : Nat) (y : Nat) := decide (y=x)
def colCount (x : Nat) (l : List Cell) := hits (fun a => eqAt x a.1) l
def colSum (xs : List Nat) : Nat → Nat
  | 0 => 0
  | a+1 => colSum xs a + hits (eqAt a) xs
theorem colSum_nil (a : Nat) : colSum [] a=0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [colSum,hits,ih]
theorem colSum_cons (x : Nat) (xs : List Nat) (a : Nat) :
    colSum (x::xs) a = colSum xs a + if x<a then 1 else 0 := by
  induction a with
  | zero => simp [colSum]
  | succ a ih =>
    simp only [colSum,hits,ih,eqAt,decide_eq_true_eq]
    split <;> split <;> split <;> omega
theorem colSum_length (xs : List Nat) (a : Nat) (h : ∀ x∈xs, x<a) :
    colSum xs a=xs.length := by
  induction xs with
  | nil => simp [colSum_nil]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [colSum_cons,hx,ht]

def extra (xs : List Nat) (a : Nat) := (List.range a).filter fun c => decide (1<hits (eqAt c) xs)
theorem extra_bound (xs : List Nat) (a : Nat) (h : ∀ x<a, 0<hits (eqAt x) xs) :
    a+(extra xs a).length ≤ colSum xs a := by
  induction a with
  | zero => simp [extra,List.range,List.range.loop,colSum]
  | succ a ih =>
    have ht := ih (fun x hx => h x (by omega))
    have ha := h a (by omega)
    unfold extra at *
    rw [List.range_succ,List.filter_append,List.length_append,colSum]
    by_cases hc : 1<hits (eqAt a) xs <;> simp [hc] <;> omega

def bad (a k : Nat) (es : List Nat) : List Nat :=
    (List.range (k+1)).flatMap fun d => es.map (fun c => d+c) ++ es.map (fun c => d+(a-1-c))
theorem bad_length_aux (a : Nat) (ds es : List Nat) :
    (ds.flatMap fun d => es.map (fun c => d+c) ++ es.map (fun c => d+(a-1-c))).length =
    ds.length*(2*es.length) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega
theorem bad_length (a k : Nat) (es : List Nat) :
    (bad a k es).length=(k+1)*(2*es.length) := by
  unfold bad
  rw [bad_length_aux,List.length_range]

theorem cover_length (good bad : List Nat) (nd : good.Nodup)
    (cover : ∀ x∈good, x∈bad) : good.length≤bad.length := by
  induction good generalizing bad with
  | nil => simp
  | cons x xs ih =>
    have hx := cover x (by simp)
    obtain ⟨l,r,he⟩ := List.append_of_mem hx
    subst bad
    have ndx := List.nodup_cons.mp nd
    have hc : ∀ y∈xs, y∈l++r := by
      intro y hy
      have hm := cover y (by simp [hy])
      have hne : y≠x := by intro hh; subst y; exact ndx.1 hy
      simpa [hne] using hm
    have hi := ih (l++r) ndx.2 hc
    simp only [List.length_append,List.length_cons] at *
    omega

theorem nodup_shift (l : List Nat) (d : Nat) (nd : l.Nodup) :
    (l.map fun x => d+x).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hn := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have hh : y=x := by simp only at he; omega
      subst y
      exact hn.1 hy
    · exact ih hn.2

theorem safe_col (n k : Nat) (hk : 2*k*k+6*k<n) (b : List Nat)
    (hb : b.length≤(k+1)*(2*k)) :
    ∃ x, 2*k≤x ∧ x<n-2*k ∧ x∉b := by
  let good := (List.range (n-4*k)).map fun j => 2*k+j
  have hnd : good.Nodup := nodup_shift _ _ List.nodup_range
  classical
  by_cases hc : ∃ x∈good, x∉b
  · obtain ⟨x,hx,hb⟩ := hc
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hx
    subst x
    have hj' := List.mem_range.mp hj
    exact ⟨2*k+j,by omega,by omega,hb⟩
  · have hcover : ∀ x∈good, x∈b := by
      intro x hx
      by_cases hm : x∈b
      · exact hm
      · exact False.elim (hc ⟨x,hx,hm⟩)
    have hlen := cover_length good b hnd hcover
    simp [good] at hlen
    have he : (k+1)*(2*k)=2*k*k+2*k := by
      rw [Nat.add_mul,Nat.one_mul]
      simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    omega

theorem from_extra_bad (a k d c : Nat) (es : List Nat)
    (hd : d≤k) (hc : c∈es) (flip : Bool) :
    d+(if flip then a-1-c else c) ∈ bad a k es := by
  unfold bad
  apply List.mem_flatMap.mpr
  refine ⟨d,List.mem_range.mpr (by omega),?_⟩
  cases flip
  · apply List.mem_append.mpr
    left
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  · apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨c,hc,rfl⟩

def shiftX (a d : Nat) (flip : Bool) (c : Nat) : Nat :=
    d+(if flip then a-1-c else c)

theorem col_transport (xs : List Nat) (a d x : Nat) (flip : Bool)
    (bounded : ∀ y∈xs, y<a) (lo : d≤x) (hi : x-d<a) :
    hits (eqAt x) (xs.map (shiftX a d flip)) =
      hits (eqAt (if flip then a-1-(x-d) else x-d)) xs := by
  rw [hits_map]
  apply hits_congr
  intro y hy
  have hh := bounded y hy
  unfold eqAt shiftX
  apply decide_eq_decide.mpr
  cases flip <;> simp <;> omega

theorem square_col_count (n x : Nat) (hx : x<n) :
    colCount x ((List.range n).flatMap fun a => (List.range n).map fun b => (a,b)) = n := by
  have hr : hits (eqAt x) (List.range n) = if x<n then 1 else 0 := by
    clear hx
    induction n with
    | zero => simp [List.range,List.range.loop,hits]
    | succ n ih =>
      rw [List.range_succ,hits_append,ih]
      simp only [hits,eqAt,decide_eq_true_eq,Nat.add_zero]
      split <;> split <;> split <;> omega
  have ha (xs ys : List Nat) :
      colCount x (xs.flatMap fun a => ys.map fun b => (a,b)) =
      hits (eqAt x) xs * ys.length := by
    induction xs with
    | nil => simp [colCount,hits]
    | cons a xs ih =>
      unfold colCount at *
      rw [List.flatMap_cons,hits_append,hits_map,ih]
      by_cases h : a=x
      · simp [eqAt,h,hits,hits_true,Nat.add_mul]
      · simp [eqAt,h,hits,hits_false]
  rw [ha,hr,List.length_range]
  simp [hx]

theorem total_col_count (ts : List τ) (cells : τ → List Cell) (orient : τ→Bool)
    (x : Nat) (h : ∀ t∈ts, colCount x (cells t) = if orient t then 1 else 0) :
    colCount x (ts.flatMap cells)=hits orient ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold colCount at *
    rw [List.flatMap_cons,hits_append,h t (by simp),ih (fun b hb => h b (by simp [hb]))]
    rfl

theorem hits_le_length (p : α→Bool) (l : List α) : hits p l≤l.length := by
  induction l with
  | nil => simp [hits]
  | cons a l ih =>
    simp only [hits,List.length_cons]
    split <;> omega
theorem hits_all (p : α→Bool) (l : List α) (h : hits p l=l.length) :
    ∀ a∈l, p a=true := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := hits_le_length p l
    cases he : p b
    · simp [hits,he] at h
      omega
    · have ht : hits p l=l.length := by simp [hits,he] at h; omega
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact he
      · exact ih ht a ha

/-- Counting bridge for long-width tilings. Actual square partition,
prototype's horizontal profile of n cells spanning every column of width n-k,
each horizontal copy's reflected/shifted profile, and all other copies
confined outside the central n-4k columns imply that every copy is horizontal.
The geometric crossing lemma is the separate step guaranteeing confinement. -/
theorem force_horizontal (n k : Nat) (hk : 2*k*k+6*k<n)
    (xs : List Nat) (xlen : xs.length=n)
    (bounded : ∀ y∈xs, y<n-k)
    (span : ∀ y<n-k, 0<hits (eqAt y) xs)
    (ts : List τ) (cells : τ → List Cell) (orient : τ→Bool)
    (offset : τ→Nat) (flip : τ→Bool)
    (len : ts.length=n)
    (partition : (ts.flatMap cells).Perm
      ((List.range n).flatMap fun a => (List.range n).map fun b => (a,b)))
    (hor : ∀ t∈ts, orient t=true →
      offset t≤k ∧ ((cells t).map Prod.fst).Perm
        (xs.map (shiftX (n-k) (offset t) (flip t))))
    (vert : ∀ t∈ts, orient t=false →
      ∀ c∈cells t, c.1<2*k ∨ n-2*k≤c.1) :
    ∀ t∈ts, orient t=true := by
  let a := n-k
  let es := extra xs a
  have eBound : es.length≤k := by
    have he := extra_bound xs a span
    rw [colSum_length xs a bounded,xlen] at he
    dsimp [es,a] at *
    omega
  let b := bad a k es
  have hbad : b.length≤(k+1)*(2*k) := by
    change (bad a k es).length≤_
    rw [bad_length]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 eBound)
  obtain ⟨x,xlo,xhi,xsafe⟩ := safe_col n k hk b hbad
  have hx : x<n := by omega
  have hcol : ∀ t∈ts, colCount x (cells t) = if orient t then 1 else 0 := by
    intro t ht
    cases ho : orient t
    · have hv := vert t ht ho
      unfold colCount
      rw [hits_congr _ (fun _ => false) _]
      · simp [ho,hits_false]
      · intro c hc
        have h := hv c hc
        have hne : c.1≠x := by omega
        simp [eqAt,hne]
    · obtain ⟨hd,hperm⟩ := hor t ht ho
      have hlo : offset t≤x := by omega
      have hhi : x-offset t<a := by dsimp [a]; omega
      let c := if flip t then a-1-(x-offset t) else x-offset t
      have hc : c<a := by dsimp [c,a] at *; split <;> omega
      have hpc := hits_perm (eqAt x) hperm
      rw [hits_map,col_transport xs a (offset t) x (flip t) bounded hlo hhi] at hpc
      change colCount x (cells t) = hits (eqAt c) xs at hpc
      have hpos := span c hc
      have hle : hits (eqAt c) xs≤1 := by
        by_cases h : 1<hits (eqAt c) xs
        · have hem : c∈es := by
            apply List.mem_filter.mpr
            exact ⟨List.mem_range.mpr hc,by simpa using h⟩
          have hb := from_extra_bad a k (offset t) c es hd hem (flip t)
          have he : offset t+(if flip t then a-1-c else c)=x := by
            dsimp [c,a] at *
            cases hf : flip t <;> simp [hf] <;> omega
          rw [he] at hb
          exact False.elim (xsafe hb)
        · omega
      simp [ho]
      omega
  have he := total_col_count ts cells orient x hcol
  have hp := hits_perm (fun c : Cell => eqAt x c.1) partition
  change colCount x (ts.flatMap cells) =
    colCount x ((List.range n).flatMap fun a => (List.range n).map fun b => (a,b)) at hp
  rw [square_col_count n x hx,he] at hp
  exact hits_all orient ts (by rw [hp,len])

theorem hits_positive_member (p : α→Bool) (l : List α) (h : 0<hits p l) :
    ∃ a∈l, p a=true := by
  induction l with
  | nil => simp [hits] at h
  | cons a l ih =>
    by_cases ha : p a=true
    · exact ⟨a,by simp,ha⟩
    · have ht : 0<hits p l := by
        have hf : p a=false := by cases he : p a <;> simp_all
        simpa [hits,hf] using h
      obtain ⟨b,hb,pb⟩ := ih ht
      exact ⟨b,by simp [hb],pb⟩

theorem board_bounds (n : Nat) (c : Cell)
    (hc : c∈(List.range n).flatMap fun a => (List.range n).map fun b => (a,b)) :
    c.1<n ∧ c.2<n := by
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,hy2,rfl⟩ := List.mem_map.mp hy
  exact ⟨List.mem_range.mp hx,List.mem_range.mp hy2⟩

/-- The horizontal offset bound is derived from actual coverage, and the
vertical central-column avoidance is derived from its short width and a
cell touching one of the outer k columns. Only the topological fact that
every vertical copy can be chosen to touch those strips remains external. -/
theorem force_horizontal_near_edge (n k : Nat) (hk : 2*k*k+6*k<n)
    (xs : List Nat) (xlen : xs.length=n)
    (bounded : ∀ y∈xs, y<n-k)
    (span : ∀ y<n-k, 0<hits (eqAt y) xs)
    (ts : List τ) (cells : τ → List Cell) (orient : τ→Bool)
    (offset : τ→Nat) (flip : τ→Bool)
    (len : ts.length=n)
    (partition : (ts.flatMap cells).Perm
      ((List.range n).flatMap fun a => (List.range n).map fun b => (a,b)))
    (hor : ∀ t∈ts, orient t=true →
      ((cells t).map Prod.fst).Perm (xs.map (shiftX (n-k) (offset t) (flip t))))
    (vertWidth : ∀ t∈ts, orient t=false →
      ∀ c∈cells t, ∀ e∈cells t, c.1≤e.1+k)
    (vertEdge : ∀ t∈ts, orient t=false →
      ∃ e∈cells t, e.1<k ∨ n-k≤e.1) :
    ∀ t∈ts, orient t=true := by
  apply force_horizontal n k hk xs xlen bounded span ts cells orient offset flip len partition
  · intro t ht ho
    have hp := hor t ht ho
    let a := n-k
    let c := if flip t then 0 else a-1
    have hc : c<a := by dsimp [c,a]; split <;> omega
    obtain ⟨y,hy,he⟩ := hits_positive_member _ _ (span c hc)
    have hey : y=c := by simpa [eqAt] using he
    subst y
    have hm : shiftX a (offset t) (flip t) c ∈ xs.map (shiftX a (offset t) (flip t)) :=
      List.mem_map.mpr ⟨c,hy,rfl⟩
    have hm2 := hp.mem_iff.mpr hm
    obtain ⟨z,hz,hz1⟩ := List.mem_map.mp hm2
    have hb := board_bounds n z (partition.mem_iff.mp (List.mem_flatMap.mpr ⟨t,ht,hz⟩))
    have hmax : shiftX a (offset t) (flip t) c = offset t+a-1 := by
      unfold shiftX
      dsimp [c]
      cases hf : flip t <;> simp [hf] <;> omega
    have hoff : offset t≤k := by dsimp [a] at *; omega
    exact ⟨hoff,hp⟩
  · intro t ht ho c hc
    obtain ⟨e,he,hside⟩ := vertEdge t ht ho
    have h1 := vertWidth t ht ho c hc e he
    have h2 := vertWidth t ht ho e he c hc
    omega

#print axioms force_horizontal_near_edge
#print axioms force_horizontal
#print axioms safe_col
end AxisForce
