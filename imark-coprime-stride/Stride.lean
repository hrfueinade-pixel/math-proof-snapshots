import Init

namespace IMarkStride

/-- A forced two-step reset in a subtraction chain propagates along that chain. -/
theorem agree_on_class {s t N : Nat} {G F : Nat → Nat} {step : Nat → Nat → Nat}
    (hs : 0 < s) (ht : N + 2*s ≤ t)
    (hG : ∀ n, s ≤ n → G n = step n (G (n-s)))
    (hF : ∀ n, N < n → s ≤ n → F n = step n (F (n-s)))
    (force : ∀ a, step t (step (t-s) a) = 0) :
    ∀ j, F (t+j*s) = G (t+j*s) := by
  have ht₁ : s ≤ t := by omega
  have ht₂ : s ≤ t-s := by omega
  have ht₃ : N < t-s := by omega
  have ht₄ : N < t := by omega
  intro j
  induction j with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    calc
      F t = step t (step (t-s) (F (t-s-s))) := by rw [hF t ht₄ ht₁, hF (t-s) ht₃ ht₂]
      _ = 0 := force _
      _ = step t (step (t-s) (G (t-s-s))) := (force _).symm
      _ = G t := by rw [← hG (t-s) ht₂, ← hG t ht₁]
  | succ j h =>
    have eq : t+(j+1)*s = t+j*s+s := by rw [Nat.add_mul]; omega
    have le : s ≤ t+(j+1)*s := by rw [eq]; omega
    have gt : N < t+(j+1)*s := by rw [eq]; omega
    rw [hF _ gt le, hG _ le, show t+(j+1)*s-s = t+j*s by rw [eq]; omega, h]

/-- One reset in each class, synchronized with a common seed boundary,
gives permanent agreement on the entire tail. -/
theorem agree_on_tail {s N C : Nat} {G F : Nat → Nat} {step : Nat → Nat → Nat}
    (hs : 0 < s)
    (hG : ∀ n, s ≤ n → G n = step n (G (n-s)))
    (hF : ∀ n, N < n → s ≤ n → F n = step n (F (n-s)))
    (cert : ∀ r, r < s → ∃ t, N+2*s ≤ t ∧ t ≤ N+C ∧ t%s = r ∧
      ∀ a, step t (step (t-s) a) = 0) :
    ∀ n, N+C ≤ n → F n = G n := by
  intro n hn
  obtain ⟨t, lo, hi, hr, force⟩ := cert (n%s) (Nat.mod_lt n hs)
  have tn : t ≤ n := by omega
  have a := Nat.mod_add_div n s
  have b := Nat.mod_add_div t s
  rw [hr] at b
  have sub : s*(n/s-t/s) = s*(n/s)-s*(t/s) := Nat.mul_sub_left_distrib ..
  have eq : n = t + (n/s-t/s)*s := by
    rw [Nat.mul_comm (n/s-t/s) s, sub]
    omega
  rw [eq]
  exact agree_on_class hs lo hG hF force _

#print axioms IMarkStride.agree_on_tail
end IMarkStride
