import Converges
import ConcreteGame

namespace IMarkStride
open IMarkNine

/-- Normal-play Grundy value for one fixed positive subtraction stride;
below the stride division options are still present. Zero is terminal. -/
noncomputable def grundyStride (D : List Nat) (s : Nat) (hs : 0 < s) (n : Nat) : Nat :=
  if _z : n = 0 then 0 else
    mexOf ((if _sub : s ≤ n then [grundyStride D s hs (n-s)] else []) ++
       D.filterMap (fun e => if _h : 2 ≤ e ∧ e ∣ n then some (grundyStride D s hs (n/e)) else none))
termination_by n
decreasing_by
  · omega
  · exact Nat.div_lt_self (by omega) (by have := _h.1; omega)

theorem grundyStride_step (D : List Nat) (s : Nat) (hs : 0 < s)
    (n : Nat) (hn : s ≤ n) :
    grundyStride D s hs n = stepFor D (grundyStride D s hs) n (grundyStride D s hs (n-s)) := by
  rw [grundyStride]
  simp [stepFor, divisionValues, hn, show n ≠ 0 by omega]

/-- For every seed boundary, any guess that uses its own subtraction
follower and the actual division followers gives exactly the Grundy
value once the common bounded delay has passed. -/
theorem uniform_coprime_iMark (D : List Nat) (s : Nat) (hs : 0 < s)
    (nonempty : ∃ e, e ∈ D) (legal : ∀ e ∈ D, 2 ≤ e)
    (cop : ∀ e ∈ D, Nat.gcd s e = 1) :
    ∃ C, ∀ N (guess : Nat → Nat),
      (∀ n, N < n → s ≤ n →
        guess n = stepFor D (grundyStride D s hs) n (guess (n-s))) →
      ∀ n, N+C ≤ n → guess n = grundyStride D s hs n :=
  coprime_stride_converges hs nonempty legal cop
    (fun n a _ => stepFor_spec (grundyStride D s hs) legal n a)
    (grundyStride_step D s hs)

#print axioms IMarkStride.uniform_coprime_iMark
end IMarkStride
