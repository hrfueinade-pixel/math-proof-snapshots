import ConcreteStride

namespace IMark223
open IMarkNine IMarkStride IMarkReset

def D : List Nat := [2,3]
noncomputable def G : Nat → Nat := grundyStride D 2 (by decide)
noncomputable def S : Nat → Nat → Nat := stepFor D G

theorem legal : ∀ e ∈ D, 2 ≤ e := by decide

theorem gstep (n : Nat) (hn : 2 ≤ n) : G n = S n (G (n-2)) :=
  grundyStride_step D 2 (by decide) n hn

theorem zero : ZeroLaw D G S := zeroLaw_of_mex (fun n a _ => stepFor_spec G legal n a)

theorem g1 : G 1 = 0 := by
  unfold G
  rw [grundyStride]
  change mexOf [] = 0
  have h := (mexOf_spec []).2
  by_cases h0 : mexOf [] = 0
  · exact h0
  · exact False.elim (List.not_mem_nil (h 0 (by omega)))

theorem cases_d (e : Nat) (h : e ∈ D) : e=2 ∨ e=3 := by simpa [D] using h

theorem odd_zero (n : Nat) (odd : n%2=1) : G n = 0 ↔ n%4=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 2
    · have h : n=1 := by omega
      subst n
      simp [g1]
    · have big : 2 ≤ n := by omega
      have sub : G (n-2)=0 ↔ (n-2)%4=1 := ih (n-2) (by omega) (by omega)
      rw [gstep n big, zero n _ (by omega)]
      constructor
      · intro h
        by_cases p : n%4=1
        · exact p
        · exact False.elim (h.1 (sub.mpr (by omega)))
      · intro p
        refine ⟨fun z => by have := sub.mp z; omega, ?_⟩
        rintro ⟨e,he,div,z⟩
        rcases cases_d e he with rfl|rfl
        · rw [Nat.dvd_iff_mod_eq_zero] at div
          omega
        · rw [Nat.dvd_iff_mod_eq_zero] at div
          have cls : (n/3)%4=3 := by omega
          have hz := ih (n/3) (Nat.div_lt_self (by omega) (by decide)) (by omega)
          have := hz.mp z
          omega

theorem odd_reset (k : Nat) : ∀ a, S (12*k+5) (S (12*k+3) a) = 0 := by
  intro a
  have p : G (4*k+1) = 0 := (odd_zero _ (by omega)).mpr (by omega)
  have w : S (12*k+3) a ≠ 0 := by
    intro hz
    apply ((zero _ _ (by omega)).mp hz).2
    exact ⟨3,by decide,by rw [Nat.dvd_iff_mod_eq_zero]; omega,by
       rw [show (12*k+3)/3 = 4*k+1 by omega,p]⟩
  apply (zero _ _ (by omega)).mpr
  exact ⟨w, fun h => by
    obtain ⟨e,he,hd,_⟩ := h
    rcases cases_d e he with rfl|rfl <;> rw [Nat.dvd_iff_mod_eq_zero] at hd <;> omega⟩

theorem even_reset (k : Nat) (mod3 : k%3 ≠ 2) : ∀ a, S (16*k+4) (S (16*k+2) a) = 0 := by
  intro a
  have p : G (8*k+1) = 0 := (odd_zero _ (by omega)).mpr (by omega)
  have q : G (4*k+1) = 0 := (odd_zero _ (by omega)).mpr (by omega)
  have v : G (8*k+2) ≠ 0 := by
    intro hz
    rw [gstep _ (by omega)] at hz
    apply ((zero _ _ (by omega)).mp hz).2
    exact ⟨2,by decide,by rw [Nat.dvd_iff_mod_eq_zero]; omega,by
      rw [show (8*k+2)/2 = 4*k+1 by omega,q]⟩
  have w : S (16*k+2) a ≠ 0 := by
    intro hz
    apply ((zero _ _ (by omega)).mp hz).2
    exact ⟨2,by decide,by rw [Nat.dvd_iff_mod_eq_zero]; omega,by
      rw [show (16*k+2)/2 = 8*k+1 by omega,p]⟩
  apply (zero _ _ (by omega)).mpr
  refine ⟨w,?_⟩
  rintro ⟨e,he,hd,hz⟩
  rcases cases_d e he with rfl|rfl
  · rw [show (16*k+4)/2 = 8*k+2 by omega] at hz
    exact v hz
  · rw [Nat.dvd_iff_mod_eq_zero] at hd
    omega

theorem near (N p a : Nat) (hp : 0 < p) (ha : a < p) :
    ∃ k, N+4 ≤ p*k+a ∧ p*k+a ≤ N+4+(p-1) := by
  let x := N+4
  have hx := Nat.mod_add_div x p
  have hr := Nat.mod_lt x hp
  by_cases z : x%p ≤ a
  · exact ⟨x/p, by omega, by omega⟩
  · refine ⟨x/p+1,?_,?_⟩ <;> rw [Nat.mul_add,Nat.mul_one] <;> omega

theorem nearEven (N : Nat) :
    ∃ k, k%3 ≠ 2 ∧ N+4 ≤ 16*k+4 ∧ 16*k+4 ≤ N+35 := by
  let x := N+4
  let j := x/48
  have h := Nat.mod_add_div x 48
  change x%48+48*j=x at h
  have hlt := Nat.mod_lt x (by decide : 0 < 48)
  by_cases a : x%48 ≤ 4
  · exact ⟨3*j,by omega,by omega,by omega⟩
  by_cases b : x%48 ≤ 20
  · exact ⟨3*j+1,by omega,by omega,by omega⟩
  exact ⟨3*(j+1),by omega,by omega,by omega⟩

/-- Both subtraction classes synchronize at most 35 positions after
the seed boundary, using the true Grundy values at division followers. -/
theorem converge223 (N : Nat) (F : Nat → Nat)
    (hf : ∀ n, N < n → 2 ≤ n → F n = S n (F (n-2))) :
    ∀ n, N+35 ≤ n → F n = G n := by
  apply agree_on_tail (by decide : 0 < 2) gstep hf
  intro r hr
  by_cases re : r=0
  · obtain ⟨k,hk,h₁,h₂⟩ := nearEven N
    refine ⟨16*k+4,h₁,by omega,by omega,?_⟩
    intro a
    simpa only [show 16*k+4-2 = 16*k+2 by omega] using even_reset k hk a
  · obtain ⟨k,h₁,h₂⟩ := near N 12 5 (by decide) (by decide)
    refine ⟨12*k+5,h₁,by omega,by omega,?_⟩
    intro a
    simpa only [show 12*k+5-2 = 12*k+3 by omega] using odd_reset k a

#print axioms IMark223.converge223
end IMark223
