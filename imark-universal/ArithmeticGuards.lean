import GameBridge
import DivisorGuards

namespace IMarkNine

def forcingForms : List (Nat × Nat) :=
  [(630,17),(630,19),(1260,31),(3780,87),(3780,89),(3780,96),
   (3780,111),(3780,114),
   (7560,173),(7560,179),(7560,191),(7560,193),(7560,221),(7560,223),
   (7560,227),(7560,229)]

/-- Small-prime arithmetic for all sixteen guarded positions. -/
theorem small_guards {c k M : Nat} (h : (c,k) ∈ forcingForms)
    (odd : M % 2 = 1) (eleven : M % 11 = 0) (thirteen : M % 13 = 2) :
    ¬ 5 ∣ c*M+k ∧ ¬ 7 ∣ c*M+k ∧ ¬ 8 ∣ c*M+k ∧
    ¬ 9 ∣ c*M+k ∧ ¬ 11 ∣ c*M+k ∧ ¬ 13 ∣ c*M+k := by
  simp only [forcingForms, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    obtain ⟨rfl,rfl⟩ := h <;>
    simp only [Nat.dvd_iff_mod_eq_zero] <;> omega

/-- Reduce the exclusions for arbitrary legal divisors to small
congruences and avoidance of large prime factors. -/
theorem forbid_extra {D : List Nat} {M c k e : Nat}
    (legal : ∀ e ∈ D, 2 ≤ e)
    (hard : ∀ e ∈ D, e % 2 = 0 → e % 3 = 2)
    (form : (c,k) ∈ forcingForms)
    (odd : M % 2 = 1) (eleven : M % 11 = 0) (thirteen : M % 13 = 2)
    (large : ∀ p, 17 ≤ p → Atom p → p ∣ e → ¬ p ∣ c*M+k)
    (he : e ∈ D) (hd : e ∣ c*M+k) : e = 2 ∨ e = 3 := by
  by_cases e2 : e = 2
  · exact Or.inl e2
  by_cases e3 : e = 3
  · exact Or.inr e3
  exfalso
  obtain ⟨g5,g7,g8,g9,g11,g13⟩ := small_guards form odd eleven thirteen
  rcases guard_factor (legal e he) e2 e3 (hard e he) with small | ⟨p,hp,ha,pe⟩
  · rcases small with p | p | p | p | p | p
    · exact g5 (Nat.dvd_trans p hd)
    · exact g7 (Nat.dvd_trans p hd)
    · exact g8 (Nat.dvd_trans p hd)
    · exact g9 (Nat.dvd_trans p hd)
    · exact g11 (Nat.dvd_trans p hd)
    · exact g13 (Nat.dvd_trans p hd)
  · exact large p hp ha pe (Nat.dvd_trans pe hd)

/-- In the hard case, any arithmetic progression with the stated prime
avoidance supplies resets for every seed. The progression existence is
a separate arithmetic theorem, not assumed for arbitrary divisors. -/
theorem prime_progression_converges {D : List Nat} {g f : Nat → Nat}
    {step : Nat → Nat → Nat} {s M0 P : Nat}
    (h0 : M0 < P) (two : 2 ∈ D) (three : 3 ∈ D)
    (legal : ∀ e ∈ D, 2 ≤ e)
    (hard : ∀ e ∈ D, e % 2 = 0 → e % 3 = 2)
    (mex : ∀ n a, 0 < n → IMarkReset.IsMex D g n a (step n a))
    (hg : ∀ n, g (n+1) = step (n+1) (g n))
    (hf : ∀ n, s ≤ n → f (n+1) = step (n+1) (f n))
    (small : ∀ j : Nat, (M0+j*P)%2=1 ∧ (M0+j*P)%11=0 ∧ (M0+j*P)%13=2)
    (large : ∀ j p e c k, 17 ≤ p → Atom p → e ∈ D → p ∣ e →
       (c,k) ∈ forcingForms → ¬ p ∣ c*(M0+j*P)+k) :
    ∃ n, s < n ∧ n ≤ s+7560*P+57 ∧ ∀ j, f (n+j) = g (n+j) := by
  have safe (j c k : Nat) (form : (c,k) ∈ forcingForms) :
      Protected D (c*(M0+j*P)+k) := by
    obtain ⟨odd, eleven, thirteen⟩ := small j
    intro e he hd
    exact forbid_extra legal hard form odd eleven thirteen
      (fun p hp ha pe => large j p e c k hp ha he pe form) he hd
  apply protected_progression_converges h0 two three mex hg hf
  · intro j c k h
    exact safe j c k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [forcingForms, List.mem_cons, List.not_mem_nil, or_false]
      rcases h with h|h|h|h|h|h|h|h <;> simp_all)
  · intro j t ht e he hd
    have form : (7560, 2*t+1) ∈ forcingForms := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hx : 2*(3780*(M0+j*P)+t)+1 = 7560*(M0+j*P)+(2*t+1) := by omega
    rw [hx] at hd
    rcases safe j 7560 (2*t+1) form e he hd with rfl | rfl
    · have h := Nat.dvd_iff_mod_eq_zero.mp hd
      omega
    · have h := Nat.dvd_iff_mod_eq_zero.mp hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega

#print axioms IMarkNine.prime_progression_converges
end IMarkNine
