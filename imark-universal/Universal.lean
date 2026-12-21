import EasyProgression

namespace IMarkNine
open IMarkReset

/-- Every nonempty list of divisors ≥2 has bounded-gap seed convergence
for the exact one-subtraction i-Mark recurrence. All choices of seed and
initial guess share the same bound. -/
theorem universal_convergence {D : List Nat} {g : Nat → Nat}
    {step : Nat → Nat → Nat} (nonempty : ∃ d, d ∈ D)
    (legal : ∀ e ∈ D, 2 ≤ e)
    (mex : ∀ n a, 0 < n → IsMex D g n a (step n a))
    (hg : ∀ n, g (n+1) = step (n+1) (g n)) :
    ∃ C : Nat, ∀ (s : Nat) (f : Nat → Nat),
      (∀ n, s ≤ n → f (n+1) = step (n+1) (f n)) →
      ∃ t, s < t ∧ t ≤ s+C ∧ ∀ j, f (t+j) = g (t+j) := by
  by_cases ease : ∃ d, d ∈ D ∧ (2 ∈ D → d%2=0) ∧ (3 ∈ D → d%3≠2)
  · obtain ⟨d,hd,d2,d3⟩ := ease
    obtain ⟨a,P,ha,period,ok⟩ := IMarkEasy.easy_residue D d legal d2 d3
    have hp : 0 < P := by omega
    have zd : 0 < d := by have := legal d hd; omega
    refine ⟨d*P+d+1, ?_⟩
    intro s f hf
    have h1 : Bottleneck D (a+1) := fun e he => (ok e he).1
    have h2 : Bottleneck D (d*a+1) := fun e he => (ok e he).2.1
    have h3 : Bottleneck D (d*(a+1)+1) := fun e he => (ok e he).2.2
    obtain ⟨t,lo,hi,agree⟩ :=
      uniform_at_residue zd hd hp ha period h1 h2 h3 mex hg hf
    exact ⟨t,lo,by omega,agree⟩
  · have two : 2 ∈ D := by
      apply Classical.byContradiction
      intro no
      by_cases yes : 3 ∈ D
      · exact ease ⟨3,yes,fun h => False.elim (no h),fun _ => by decide⟩
      · obtain ⟨d,hd⟩ := nonempty
        exact ease ⟨d,hd,fun h => False.elim (no h),fun h => False.elim (yes h)⟩
    have three : 3 ∈ D := by
      apply Classical.byContradiction
      intro no
      exact ease ⟨2,two,fun _ => by decide,fun h => False.elim (no h)⟩
    have hard (d : Nat) (hd : d ∈ D) (even : d%2=0) : d%3=2 := by
      apply Classical.byContradiction
      intro no
      exact ease ⟨d,hd,fun _ => even,fun _ => no⟩
    exact hard_family_converges two three legal hard mex hg

#print axioms IMarkNine.universal_convergence
end IMarkNine
