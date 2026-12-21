import Universal

namespace IMarkNine
open IMarkReset

private theorem exists_absent (xs : List Nat) : ∃ n, n ∉ xs := by
  apply Classical.byContradiction
  intro no
  have yes (n : Nat) (_ : n ∈ List.range (xs.length+1)) : n ∈ xs := by
    apply Classical.byContradiction
    intro hn
    exact no ⟨n,hn⟩
  have len := inclusion_length List.nodup_range yes
  rw [List.length_range] at len
  omega

private theorem min_from (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ k, k < n ∧ P k
    · obtain ⟨k,lt,h⟩ := earlier
      exact ih k lt h
    · exact ⟨n,hn,fun k lt h => earlier ⟨k,lt,h⟩⟩

private theorem exists_mex (xs : List Nat) :
    ∃ m, m ∉ xs ∧ ∀ k, k < m → k ∈ xs := by
  obtain ⟨n,hn⟩ := exists_absent xs
  obtain ⟨m,hm,lower⟩ := min_from (fun j => j ∉ xs) n hn
  exact ⟨m,hm,fun k hk => Classical.byContradiction (lower k hk)⟩

noncomputable def mexOf (xs : List Nat) : Nat :=
  Classical.choose (exists_mex xs)

theorem mexOf_spec (xs : List Nat) :
    mexOf xs ∉ xs ∧ ∀ k, k < mexOf xs → k ∈ xs :=
  Classical.choose_spec (exists_mex xs)

def divisionValues (D : List Nat) (g : Nat → Nat) (n : Nat) : List Nat :=
  D.filterMap fun e => if 2 ≤ e ∧ e ∣ n then some (g (n/e)) else none

noncomputable def stepFor (D : List Nat) (g : Nat → Nat) (n a : Nat) : Nat :=
  mexOf (a :: divisionValues D g n)

theorem stepFor_spec {D : List Nat} (g : Nat → Nat)
    (Dvalid : ∀ e ∈ D, 2 ≤ e) (n a : Nat) :
    IsMex D g n a (stepFor D g n a) := by
  have equiv (x : Nat) : x ∈ a :: divisionValues D g n ↔ Seen D g n a x := by
    rw [List.mem_cons, Seen]
    apply or_congr Iff.rfl
    constructor
    · intro hx
      obtain ⟨e, he, hv⟩ := List.mem_filterMap.mp hx
      split at hv
      next h => exact ⟨e,he,h.2,(Option.some.inj hv).symm⟩
      next _ => contradiction
    · rintro ⟨e,he,hd,rfl⟩
      apply List.mem_filterMap.mpr
      exact ⟨e,he,by simp [Dvalid e he,hd]⟩
  obtain ⟨absent, lower⟩ := mexOf_spec (a :: divisionValues D g n)
  exact ⟨fun hx => absent ((equiv _).mpr hx), fun y hy => (equiv y).mp (lower y hy)⟩

/-- Exact Grundy values of the game, with no option from zero. -/
noncomputable def grundy (D : List Nat) (n : Nat) : Nat :=
  if _z : n=0 then 0 else
    mexOf (grundy D (n-1) ::
      D.filterMap (fun e => if _h : 2 ≤ e ∧ e ∣ n then some (grundy D (n/e)) else none))
termination_by n
decreasing_by
  · omega
  · exact Nat.div_lt_self (by omega) (by have := _h.1; omega)

theorem grundy_succ (D : List Nat) (n : Nat) :
    grundy D (n+1) = stepFor D (grundy D) (n+1) (grundy D n) := by
  rw [grundy]
  simp [stepFor, divisionValues]

/-- A guess from an arbitrary seed value, using the exact division
followers and its own preceding guess for subtraction. -/
noncomputable def guess (D : List Nat) (s initial : Nat) : Nat → Nat
  | 0 => initial
  | j+1 => stepFor D (grundy D) (s+j+1) (guess D s initial j)

theorem uniform_iMark (D : List Nat) (nonempty : ∃ d, d ∈ D)
    (legal : ∀ e ∈ D, 2 ≤ e) :
    ∃ C : Nat, ∀ (s initial : Nat), ∃ delay, 0 < delay ∧ delay ≤ C ∧
      ∀ j, guess D s initial (delay+j) = grundy D (s+delay+j) := by
  obtain ⟨C, h⟩ := universal_convergence nonempty legal
    (fun n a _ => stepFor_spec (grundy D) legal n a) (grundy_succ D)
  refine ⟨C, ?_⟩
  intro s initial
  let f (n : Nat) := guess D s initial (n-s)
  have hf (n : Nat) (hs : s ≤ n) :
      f (n+1) = stepFor D (grundy D) (n+1) (f n) := by
    dsimp [f]
    rw [show n+1-s = (n-s)+1 by omega, guess]
    rw [show s+(n-s)+1 = n+1 by omega]
  obtain ⟨t, lo, hi, ht⟩ := h s f hf
  refine ⟨t-s, by omega, by omega, ?_⟩
  intro j
  have ej : t+j-s = t-s+j := by omega
  have es : s+(t-s)+j = t+j := by omega
  simpa only [f,ej,es] using ht j

#print axioms IMarkNine.uniform_iMark
end IMarkNine
