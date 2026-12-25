import UpperFramework

namespace QGT

/-- A rectangle of possible pairs, using the original global labels. -/
structure Rectangle where
  row : Nat → Prop
  col : Nat → Prop

def rectHas (R : Rectangle) (i j : Nat) : Prop := R.row i ∧ R.col j

def rectsHas : List Rectangle → Nat → Nat → Prop
  | [], _, _ => False
  | R :: Rs, i, j => rectHas R i j ∨ rectsHas Rs i j

def rectCut (rows pool : Nat) (ra ca : Bool) (R : Rectangle) : Rectangle :=
  ⟨fun i => R.row i ∧ member pool i = ra,
   fun j => R.col j ∧ member pool (rows+j) = ca⟩

def rectZero (rows pool : Nat) : List Rectangle → List Rectangle
  | [] => []
  | R::Rs => rectCut rows pool false false R :: rectZero rows pool Rs

def rectOne (rows pool : Nat) : List Rectangle → List Rectangle
  | [] => []
  | R::Rs => rectCut rows pool false true R ::
             rectCut rows pool true false R :: rectOne rows pool Rs

def rectTwo (rows pool : Nat) : List Rectangle → List Rectangle
  | [] => []
  | R::Rs => rectCut rows pool true true R :: rectTwo rows pool Rs

theorem rectZero_iff (rows pool : Nat) (Rs : List Rectangle) (i j : Nat) :
    rectsHas (rectZero rows pool Rs) i j ↔
      Branch rows pool 0 (rectsHas Rs) i j := by
  induction Rs with
  | nil => simp [rectZero, rectsHas, Branch]
  | cons R Rs ih =>
    simp only [rectZero, rectsHas, rectHas, rectCut, Branch] at *
    rw [ih]
    cases a : member pool i <;> cases b : member pool (rows+j) <;>
      simp [answer,a,b]

theorem rectOne_iff (rows pool : Nat) (Rs : List Rectangle) (i j : Nat) :
    rectsHas (rectOne rows pool Rs) i j ↔
      Branch rows pool 1 (rectsHas Rs) i j := by
  induction Rs with
  | nil => simp [rectOne, rectsHas, Branch]
  | cons R Rs ih =>
    simp only [rectOne, rectsHas, rectHas, rectCut, Branch] at *
    rw [ih]
    cases a : member pool i <;> cases b : member pool (rows+j) <;>
      simp [answer,a,b]

theorem rectTwo_iff (rows pool : Nat) (Rs : List Rectangle) (i j : Nat) :
    rectsHas (rectTwo rows pool Rs) i j ↔
      Branch rows pool 2 (rectsHas Rs) i j := by
  induction Rs with
  | nil => simp [rectTwo, rectsHas, Branch]
  | cons R Rs ih =>
    simp only [rectTwo, rectsHas, rectHas, rectCut, Branch] at *
    rw [ih]
    cases a : member pool i <;> cases b : member pool (rows+j) <;>
      simp [answer,a,b]

theorem solvable_congr {C D : Nat → Nat → Prop} {rows budget : Nat}
    (h : ∀ i j, C i j ↔ D i j) :
    Solvable rows budget C ↔ Solvable rows budget D :=
  ⟨fun hc => solvable_restrict hc (fun i j hj => (h i j).mpr hj),
   fun hd => solvable_restrict hd (fun i j hj => (h i j).mp hj)⟩

/-- For arbitrary labelled rectangle unions, the exact recurrence is itself
    again expressed using rectangle unions. No disjointness is required for
    this set-theoretic identity. -/
theorem solvable_rect_succ (rows r : Nat) (Rs : List Rectangle) :
    Solvable rows (r+1) (rectsHas Rs) ↔
      Terminal (rectsHas Rs) ∨ ∃ p,
        Solvable rows r (rectsHas (rectZero rows p Rs)) ∧
        Solvable rows r (rectsHas (rectOne rows p Rs)) ∧
        Solvable rows r (rectsHas (rectTwo rows p Rs)) := by
  rw [solvable_succ_iff]
  constructor
  · rintro (ht | ⟨p,h0,h1,h2⟩)
    · exact Or.inl ht
    · exact Or.inr ⟨p,(solvable_congr (rectZero_iff rows p Rs)).mpr h0,
        (solvable_congr (rectOne_iff rows p Rs)).mpr h1,
        (solvable_congr (rectTwo_iff rows p Rs)).mpr h2⟩
  · rintro (ht | ⟨p,h0,h1,h2⟩)
    · exact Or.inl ht
    · exact Or.inr ⟨p,(solvable_congr (rectZero_iff rows p Rs)).mp h0,
        (solvable_congr (rectOne_iff rows p Rs)).mp h1,
        (solvable_congr (rectTwo_iff rows p Rs)).mp h2⟩

#print axioms rectZero_iff
#print axioms rectOne_iff
#print axioms rectTwo_iff
#print axioms solvable_rect_succ

end QGT
