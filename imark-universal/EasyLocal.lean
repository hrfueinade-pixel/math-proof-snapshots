import Init

namespace IMarkEasy

def ok (e d a : Nat) : Prop :=
  ¬ e ∣ a+1 ∧ ¬ e ∣ d*a+1 ∧ ¬ e ∣ d*(a+1)+1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
/-- Only the small prime factors require coordination. A modulus of 36
handles 4, 9, 6 unconditionally and 2, 3 whenever the fixed d permits. -/
theorem local36 : ∀ d ∈ List.range 36, ∃ a ∈ List.range 36,
    ok 4 d a ∧ ok 9 d a ∧ ok 6 d a ∧
    (d % 2 = 0 → ok 2 d a) ∧
    (d % 3 ≠ 2 → ok 3 d a) := by
  unfold ok
  decide

#print axioms IMarkEasy.local36

end IMarkEasy
