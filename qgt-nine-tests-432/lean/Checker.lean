import Init

namespace QGT

/-- An adaptive pool tree. A stop supplies the decoded row and local column. -/
inductive Tree where
  | stop (row col : Nat)
  | ask (pool : Nat) (zero one two : Tree)

/-- The shores have disjoint labels, with column j labelled rows + j. -/
def member (pool label : Nat) : Bool :=
  Nat.beq ((pool >>> label) % 2) 1

def answer (pool rows i j : Nat) : Nat :=
  (member pool i).toNat + (member pool (rows + j)).toNat

/-- Budgeted interaction. A test without remaining fuel fails. -/
def run (rows i j : Nat) : Nat → Tree → Option (Nat × Nat)
  | _, .stop a b => some (a,b)
  | 0, .ask .. => none
  | k+1, .ask p z o t =>
    match answer p rows i j with
    | 0 => run rows i j k z
    | 1 => run rows i j k o
    | _ => run rows i j k t

/-- A zero-error strategy must actually return the hidden pair. -/
def Identifies (rows cols budget : Nat) (tree : Tree) : Prop :=
  ∀ i j : Nat, i < rows → j < cols →
    run rows i j budget tree = some (i,j)

/-- Enumerate [0,n) with a proof-friendly recursion. -/
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

private theorem and_true {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨rfl,rfl⟩

theorem every_sound {f : Nat → Bool} {n : Nat} (h : every f n = true)
    (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have both := and_true (show (f n && every f n) = true from h)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl lt => exact ih both.2 lt
    | inr eq => exact eq.symm ▸ both.1

def check (rows cols budget : Nat) (tree : Tree) : Bool :=
  every (fun i => every (fun j =>
    decide (run rows i j budget tree = some (i,j))) cols) rows

theorem check_sound {rows cols budget : Nat} {tree : Tree}
    (ok : check rows cols budget tree = true) :
    Identifies rows cols budget tree := by
  intro i j hi hj
  exact of_decide_eq_true (every_sound (every_sound ok i hi) j hj)

#print axioms check_sound
end QGT
