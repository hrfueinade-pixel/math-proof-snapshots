import Lean
namespace QGTUpper

def bit (x : Bool) : Nat := if x then 1 else 0

def answer {L R : Type} (A : L → Bool) (B : R → Bool) (l : L) (r : R) : Nat :=
  bit (A l) + bit (B r)

def Split {L R : Type} (E : L → R → Prop) (A : L → Bool) (B : R → Bool)
    (j : Nat) (l : L) (r : R) : Prop :=
  E l r ∧ answer A B l r = j

def Wins {L R : Type} (E : L → R → Prop) : Nat → Prop
  | 0 => ∀ l r l' r', E l r → E l' r' → l = l' ∧ r = r'
  | n+1 => ∃ A : L → Bool, ∃ B : R → Bool,
      ∀ j, j < 3 → Wins (Split E A B j) n

/-- Restrict to any subgraph, and simultaneously relabel either shore.
    No surjectivity needed: it suffices to inject the retained vertices. -/
theorem pullback {L R L' R' : Type} (f : L' → L) (g : R' → R)
    (hf : ∀ {x y}, f x = f y → x = y)
    (hg : ∀ {x y}, g x = g y → x = y)
    (n : Nat) (E : L → R → Prop) (E' : L' → R' → Prop)
    (sub : ∀ l r, E' l r → E (f l) (g r)) (h : Wins E n) :
    Wins E' n := by
  induction n generalizing E E' with
  | zero =>
    intro l r l' r' hl hr
    have q := h (f l) (g r) (f l') (g r') (sub l r hl) (sub l' r' hr)
    exact ⟨hf q.1, hg q.2⟩
  | succ n ih =>
    rcases h with ⟨A,B,t⟩
    refine ⟨A ∘ f, B ∘ g, ?_⟩
    intro j hj
    apply ih (Split E A B j) (Split E' (A ∘ f) (B ∘ g) j) _ (t j hj)
    intro l r q
    exact ⟨sub l r q.1, q.2⟩

theorem split_one {L R : Type} (E : L → R → Prop)
    (A : L → Bool) (B : R → Bool) (l : L) (r : R) :
    Split E A B 1 l r ↔ E l r ∧
      ((A l = true ∧ B r = false) ∨ (A l = false ∧ B r = true)) := by
  cases ha : A l <;> cases hb : B r <;> simp [Split, answer, bit, ha, hb]

def rootCap (a : Nat) : Nat :=
  if a = 0 then 198 else if a = 1 then 206 else if a = 2 then 214
  else if a = 3 then 225 else 231

/-- Numeric root pruning only; cap soundness is not proved here. -/
theorem root_candidates (a x : Nat) (ha : a ≤ 4) (hx : x ≤ 433)
    (h1 : x ≤ rootCap a) (h0 : 433-x ≤ rootCap a) :
    (a = 3 ∧ 208 ≤ x ∧ x ≤ 225) ∨ (a = 4 ∧ 202 ≤ x ∧ x ≤ 231) := by
  have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases hc with h | h | h | h | h <;> subst a <;>
    simp [rootCap] at h0 h1 <;> omega

end QGTUpper


namespace QGTUpper

theorem pad {L R : Type} (E : L → R → Prop) (n : Nat) (h : Wins E n) :
    Wins E (n+1) := by
  refine ⟨fun _ => false, fun _ => false, ?_⟩
  intro j hj
  apply pullback (fun l => l) (fun r => r) (fun h => h) (fun h => h) n E
  · intro l r he
    exact he.1
  · exact h

theorem complement_answer {L R : Type} (A : L → Bool) (B : R → Bool) (l : L) (r : R) :
    answer (fun x => !(A x)) (fun y => !(B y)) l r = 2 - answer A B l r := by
  cases ha : A l <;> cases hb : B r <;> simp [answer,bit,ha,hb]

def candidateCount : Nat :=
  ((List.range 5).flatMap (fun a =>
    (List.range 434).filter (fun x => decide (x ≤ rootCap a ∧ 433-x ≤ rootCap a)))).length

theorem exactly48 : candidateCount = 48 := by decide

#print axioms pullback
#print axioms split_one
#print axioms root_candidates
#print axioms pad
#print axioms complement_answer
#print axioms exactly48
end QGTUpper

namespace QGTUpper

def masks : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => (masks n).flatMap fun f => [Fin.cases false f, Fin.cases true f]

theorem masks_complete (n : Nat) (f : Fin n → Bool) : f ∈ masks n := by
  induction n with
  | zero =>
    have eq : f = Fin.elim0 := funext fun x => x.elim0
    simp [masks, eq]
  | succ n ih =>
    have eq : f = Fin.cases (f 0) (fun i => f i.succ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [masks, List.mem_flatMap]
    refine ⟨fun i => f i.succ, ih _, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    cases h : f 0
    · exact Or.inl (by simpa [h] using eq)
    · exact Or.inr (by simpa [h] using eq)

abbrev S (l r : Nat) := List (Fin l × Fin r)

def rel (s : S l r) (i : Fin l) (j : Fin r) : Prop := (i,j) ∈ s

def child (s : S l r) (a : Fin l → Bool) (b : Fin r → Bool) (k : Nat) : S l r :=
  s.filter fun e => answer a b e.1 e.2 == k

def canWin (l r : Nat) : Nat → S l r → Bool
  | 0, [] => true
  | 0, e :: es => es.all (· == e)
  | n+1, s =>
    (masks l).any fun a =>
      (masks r).any fun b =>
        [0,1,2].all fun k => canWin l r n (child s a b k)

theorem child_rel (s : S l r) (a : Fin l → Bool) (b : Fin r → Bool) (k : Nat) :
    rel (child s a b k) = Split (rel s) a b k := by
  funext i j
  apply propext
  simp [rel, child, Split]

theorem canWin_iff (l r n : Nat) (s : S l r) :
    canWin l r n s = true ↔ Wins (rel s) n := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => simp [canWin, Wins, rel]
    | cons e es =>
      simp only [canWin, List.all_eq_true, beq_iff_eq]
      constructor
      · intro h i j i' j' hij hij'
        have same (x : Fin l × Fin r) (hx : x ∈ e :: es) : x = e := by
          rcases List.mem_cons.mp hx with q | q
          · exact q
          · exact h x q
        have eq := (same _ hij).trans (same _ hij').symm
        exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
      · intro h x hx
        obtain ⟨h1,h2⟩ := h x.1 x.2 e.1 e.2
          (List.mem_cons_of_mem _ hx) (List.mem_cons_self)
        exact Prod.ext h1 h2
  | succ n ih =>
    simp only [canWin, List.any_eq_true, List.all_eq_true, ih, child_rel, Wins]
    constructor
    · rintro ⟨a,_,b,_,h⟩
      exact ⟨a,b,fun k hk => h k (by
        have eq : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases eq with eq | eq | eq <;> simp [eq])⟩
    · rintro ⟨a,b,h⟩
      refine ⟨a,masks_complete _ a,b,masks_complete _ b,?_⟩
      intro k hk
      apply h
      simp at hk
      omega

def rect (l r : Nat) : S l r :=
  (List.ofFn (id : Fin l → Fin l)).flatMap fun i => (List.ofFn (id : Fin r → Fin r)).map fun j => (i,j)

theorem rect_rel (l r : Nat) : rel (rect l r) = (fun _ _ => True) := by
  funext i j
  apply propext
  simp [rect, rel, List.mem_flatMap, List.mem_ofFn]

theorem no2x4in2 : ¬ Wins (fun (_ : Fin 2) (_ : Fin 4) => True) 2 := by
  rw [← rect_rel, ← canWin_iff]
  decide

#print axioms canWin_iff
#print axioms no2x4in2

end QGTUpper

namespace QGTUpper

theorem yes2x3in2 : Wins (fun (_ : Fin 2) (_ : Fin 3) => True) 2 := by
  rw [← rect_rel, ← canWin_iff]
  decide

theorem cap2in2 (r : Nat)
    (h : Wins (fun (_ : Fin 2) (_ : Fin r) => True) 2) : r ≤ 3 := by
  suffices hn : ¬ 4 ≤ r by omega
  intro hr
  let f : Fin 4 → Fin r := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩
  apply no2x4in2
  exact pullback id f (fun h => h) (fun h => Fin.ext (congrArg (fun x : Fin r => x.val) h))
    2 _ _ (fun _ _ _ => True.intro) h

#print axioms yes2x3in2
#print axioms cap2in2

end QGTUpper

namespace QGTUpper

 
/-- A concrete relabeling preserving both candidate state and selected bits
    preserves every child budget, in both directions. -/
theorem relabel_child {L R L' R' : Type} (E : L → R → Prop) (F : L' → R' → Prop)
    (f : L' → L) (g : R' → R) (f' : L → L') (g' : R → R')
    (hf : ∀ x, f' (f x) = x) (hg : ∀ y, g' (g y) = y)
    (hf' : ∀ x, f (f' x) = x) (hg' : ∀ y, g (g' y) = y)
    (hrel : ∀ x y, F x y ↔ E (f x) (g y))
    (a : L → Bool) (b : R → Bool) (k n : Nat) :
    Wins (Split F (a ∘ f) (b ∘ g) k) n ↔ Wins (Split E a b k) n := by
  have f_inj : ∀ {x y}, f x = f y → x = y := fun h => by
    simpa only [hf] using congrArg f' h
  have g_inj : ∀ {x y}, g x = g y → x = y := fun h => by
    simpa only [hg] using congrArg g' h
  have f'_inj : ∀ {x y}, f' x = f' y → x = y := fun h => by
    simpa only [hf'] using congrArg f h
  have g'_inj : ∀ {x y}, g' x = g' y → x = y := fun h => by
    simpa only [hg'] using congrArg g h
  constructor
  · intro h
    apply pullback f' g' f'_inj g'_inj n _ _ _ h
    intro x y hxy
    exact ⟨(hrel _ _).mpr (by simpa only [hf',hg'] using hxy.1),
      by simpa only [answer, Function.comp_apply, hf',hg'] using hxy.2⟩
  · intro h
    exact pullback f g f_inj g_inj n _ _
      (fun x y hxy => ⟨(hrel x y).mp hxy.1,hxy.2⟩) h

#print axioms relabel_child
end QGTUpper

namespace QGTUpper
-- Selected/unselected fiber rearrangement: enumerate each fiber by its count,
-- then combine the two enumerations without assuming a global enumeration.
def Fiber {L : Type} (p : L → Bool) (b : Bool) := {x : L // p x = b}

def joinFibers {L L' : Type} {p : L → Bool} {q : L' → Bool}
    (f : (b : Bool) → Fiber p b → Fiber q b) (x : L) : L' :=
  (f (p x) ⟨x,rfl⟩).val

theorem joinFibers_bit {L L' : Type} {p : L → Bool} {q : L' → Bool}
    (f : (b : Bool) → Fiber p b → Fiber q b) (x : L) :
    q (joinFibers f x) = p x := (f (p x) ⟨x,rfl⟩).property

theorem joinFibers_left_inv {L L' : Type} {p : L → Bool} {q : L' → Bool}
    (f : (b : Bool) → Fiber p b → Fiber q b)
    (g : (b : Bool) → Fiber q b → Fiber p b)
    (h : ∀ b x, g b (f b x) = x) (x : L) :
    joinFibers g (joinFibers f x) = x := by
  have aux (b : Bool) (y : Fiber q b) :
      joinFibers g y.val = (g b y).val := by
    unfold joinFibers
    rcases y with ⟨y,hy⟩
    cases hy
    rfl
  exact (aux (p x) (f (p x) ⟨x,rfl⟩)).trans (congrArg Subtype.val (h _ _))

#print axioms joinFibers_bit
#print axioms joinFibers_left_inv
end QGTUpper

namespace QGTUpper

/-- Candidate edges are precisely the disjoint complete rectangles. -/
def components {ι : Type} {L R : ι → Type}
    (x : Sigma L) (y : Sigma R) : Prop := x.1 = y.1

/-- For each component and shore one needs only the two Boolean fibers.
    Choosing bijections via Fin of the common count gives the count symmetry
    used in the compressed recurrence. -/
theorem component_child_fibers {ι : Type} {L R L' R' : ι → Type}
    (a : (i : ι) → L i → Bool) (b : (i : ι) → R i → Bool)
    (a' : (i : ι) → L' i → Bool) (b' : (i : ι) → R' i → Bool)
    (f : (i : ι) → (c : Bool) → Fiber (a' i) c → Fiber (a i) c)
    (g : (i : ι) → (c : Bool) → Fiber (b' i) c → Fiber (b i) c)
    (f' : (i : ι) → (c : Bool) → Fiber (a i) c → Fiber (a' i) c)
    (g' : (i : ι) → (c : Bool) → Fiber (b i) c → Fiber (b' i) c)
    (hf : ∀ i c x, f' i c (f i c x) = x)
    (hg : ∀ i c x, g' i c (g i c x) = x)
    (hf' : ∀ i c x, f i c (f' i c x) = x)
    (hg' : ∀ i c x, g i c (g' i c x) = x)
    (k n : Nat) :
    Wins (Split components (fun x : Sigma L' => a' x.1 x.2)
      (fun x : Sigma R' => b' x.1 x.2) k) n ↔
    Wins (Split components (fun x : Sigma L => a x.1 x.2)
      (fun x : Sigma R => b x.1 x.2) k) n := by
  let F (x : Sigma L') : Sigma L := ⟨x.1, joinFibers (f x.1) x.2⟩
  let G (x : Sigma R') : Sigma R := ⟨x.1, joinFibers (g x.1) x.2⟩
  let F' (x : Sigma L) : Sigma L' := ⟨x.1, joinFibers (f' x.1) x.2⟩
  let G' (x : Sigma R) : Sigma R' := ⟨x.1, joinFibers (g' x.1) x.2⟩
  have ha : (fun x : Sigma L => a x.1 x.2) ∘ F = fun x => a' x.1 x.2 :=
    funext fun x => joinFibers_bit (f x.1) x.2
  have hb : (fun x : Sigma R => b x.1 x.2) ∘ G = fun x => b' x.1 x.2 :=
    funext fun x => joinFibers_bit (g x.1) x.2
  rw [← ha, ← hb]
  apply relabel_child components components F G F' G'
  · intro x
    cases x with
    | mk i x => exact congrArg (Sigma.mk i) (joinFibers_left_inv _ _ (hf i) x)
  · intro x
    cases x with
    | mk i x => exact congrArg (Sigma.mk i) (joinFibers_left_inv _ _ (hg i) x)
  · intro x
    cases x with
    | mk i x => exact congrArg (Sigma.mk i) (joinFibers_left_inv _ _ (hf' i) x)
  · intro x
    cases x with
    | mk i x => exact congrArg (Sigma.mk i) (joinFibers_left_inv _ _ (hg' i) x)
  · intro x y
    rfl

#print axioms component_child_fibers
end QGTUpper
