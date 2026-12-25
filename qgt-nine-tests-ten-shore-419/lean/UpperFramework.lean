import Checker
import Lean

namespace QGT

/-- A labelled candidate relation is solvable when one strategy identifies every
    pair still possible, not only those in a full rectangle. -/
def Solvable (rows budget : Nat) (C : Nat → Nat → Prop) : Prop :=
  ∃ tree : Tree, ∀ i j, C i j → run rows i j budget tree = some (i,j)

def Terminal (C : Nat → Nat → Prop) : Prop :=
  ∃ a b, ∀ i j, C i j → (a,b) = (i,j)

def Branch (rows pool outcome : Nat) (C : Nat → Nat → Prop) : Nat → Nat → Prop :=
  fun i j => C i j ∧ answer pool rows i j = outcome

theorem answer_le_two (pool rows i j : Nat) : answer pool rows i j ≤ 2 := by
  unfold answer
  cases member pool i <;> cases member pool (rows+j) <;> decide

theorem terminal_solvable {C : Nat → Nat → Prop} (h : Terminal C)
    (rows budget : Nat) : Solvable rows budget C := by
  obtain ⟨a,b,ha⟩ := h
  refine ⟨Tree.stop a b, ?_⟩
  intro i j hij
  cases budget <;> exact congrArg some (ha i j hij)

theorem solvable_restrict {C D : Nat → Nat → Prop} {rows budget : Nat}
    (h : Solvable rows budget C) (sub : ∀ i j, D i j → C i j) :
    Solvable rows budget D := by
  obtain ⟨tree,ht⟩ := h
  exact ⟨tree, fun i j hij => ht i j (sub i j hij)⟩

theorem solvable_zero_iff (rows : Nat) (C : Nat → Nat → Prop) :
    Solvable rows 0 C ↔ Terminal C := by
  constructor
  · rintro ⟨tree,ht⟩
    cases tree with
    | stop a b =>
      exact ⟨a,b, fun i j hij => Option.some.inj (ht i j hij)⟩
    | ask p z o t =>
      refine ⟨0,0, ?_⟩
      intro i j hij
      have H := ht i j hij
      simp [run] at H
  · intro h
    exact terminal_solvable h rows 0

/-- Exact labelled three-way minimax recurrence. This is the semantic basis of
    an exhaustive upper-bound checker; no pruning rules are assumed here. -/
theorem solvable_succ_iff (rows r : Nat) (C : Nat → Nat → Prop) :
    Solvable rows (r+1) C ↔
      Terminal C ∨ ∃ p,
        Solvable rows r (Branch rows p 0 C) ∧
        Solvable rows r (Branch rows p 1 C) ∧
        Solvable rows r (Branch rows p 2 C) := by
  constructor
  · rintro ⟨tree,ht⟩
    cases tree with
    | stop a b =>
      exact Or.inl ⟨a,b, fun i j hij => Option.some.inj (ht i j hij)⟩
    | ask p z o t =>
      apply Or.inr
      refine ⟨p, ⟨z,?_⟩, ⟨o,?_⟩, ⟨t,?_⟩⟩
      all_goals
        intro i j hij
        have H := ht i j hij.1
        simpa [run,hij.2] using H
  · rintro (ht | ⟨p,⟨z,hz⟩,⟨o,ho⟩,⟨t,ht⟩⟩)
    · exact terminal_solvable ht rows (r+1)
    · refine ⟨Tree.ask p z o t, ?_⟩
      intro i j hij
      have bnd := answer_le_two p rows i j
      have possibilities : answer p rows i j = 0 ∨ answer p rows i j = 1 ∨ answer p rows i j = 2 := by omega
      rcases possibilities with h | h | h
      · simpa [run,h] using hz i j ⟨hij,h⟩
      · simpa [run,h] using ho i j ⟨hij,h⟩
      · simpa [run,h] using ht i j ⟨hij,h⟩

theorem full_rectangle_solvable_iff (rows cols budget : Nat) :
    Solvable rows budget (fun i j => i < rows ∧ j < cols) ↔
      ∃ tree : Tree, Identifies rows cols budget tree := by
  constructor
  · rintro ⟨tree,ht⟩
    exact ⟨tree,fun i j hi hj => ht i j ⟨hi,hj⟩⟩
  · rintro ⟨tree,ht⟩
    exact ⟨tree,fun i j h => ht i j h.1 h.2⟩

#print axioms answer_le_two
#print axioms solvable_restrict
#print axioms solvable_zero_iff
#print axioms solvable_succ_iff
#print axioms full_rectangle_solvable_iff

end QGT
