import Reset
import NineCertificate

namespace IMarkNine
open IMarkReset

/-- For the forcing certificate, extra division moves must be excluded
only at the eight inference sources and eight final reset positions. -/
def Protected (D : List Nat) (n : Nat) : Prop :=
  ∀ e, e ∈ D → e ∣ n → e = 2 ∨ e = 3

theorem exact_divisions {D : List Nat} {g : Nat → Nat} {n : Nat}
    (two : 2 ∈ D) (three : 3 ∈ D) (h : Protected D n) :
    DivHasZero D g n ↔ (2 ∣ n ∧ g (n/2) = 0) ∨ (3 ∣ n ∧ g (n/3) = 0) := by
  constructor
  · rintro ⟨e, he, hen, hz⟩
    rcases h e he hen with rfl | rfl
    · exact Or.inl ⟨hen, hz⟩
    · exact Or.inr ⟨hen, hz⟩
  · rintro (⟨hdiv, hzero⟩ | ⟨hdiv, hzero⟩)
    · exact ⟨2, two, hdiv, hzero⟩
    · exact ⟨3, three, hdiv, hzero⟩

theorem protected_zero_rule {D : List Nat} {g : Nat → Nat}
    {step : Nat → Nat → Nat} {n : Nat} (hn : 0 < n)
    (two : 2 ∈ D) (three : 3 ∈ D) (h : Protected D n)
    (zero : ZeroLaw D g step) (hg : ∀ j, g (j+1) = step (j+1) (g j)) :
    g n = 0 ↔
      g (n-1) ≠ 0 ∧ ¬ ((2 ∣ n ∧ g (n/2) = 0) ∨ (3 ∣ n ∧ g (n/3) = 0)) := by
  have hstep := hg (n-1)
  rw [show n-1+1 = n by omega] at hstep
  rw [hstep, zero n (g (n-1)) hn, exact_divisions two three h]

theorem subtract_edge {D : List Nat} {g : Nat → Nat}
    {step : Nat → Nat → Nat} {n : Nat}
    (zero : ZeroLaw D g step) (hg : ∀ j, g (j+1) = step (j+1) (g j))
    (prev : g n = 0) : g (n+1) ≠ 0 := by
  rw [hg n]
  intro h
  exact ((zero (n+1) (g n) (by omega)).mp h).1 prev

theorem divide_edge {D : List Nat} {g : Nat → Nat}
    {step : Nat → Nat → Nat} {e n : Nat} (hn : 0 < n)
    (zero : ZeroLaw D g step) (hg : ∀ j, g (j+1) = step (j+1) (g j))
    (he : e ∈ D) (hd : e ∣ n) (hz : g (n/e) = 0) : g n ≠ 0 := by
  have hstep := hg (n-1)
  rw [show n-1+1 = n by omega] at hstep
  rw [hstep]
  intro h
  exact ((zero n (g (n-1)) hn).mp h).2 ⟨e, he, hd, hz⟩

/-- The exact outcome recurrence implies the fixed 15-step certificate
at any block where the eight source positions exclude extra divisors. -/
theorem protected_candidate {D : List Nat} {g : Nat → Nat}
    {step : Nat → Nat → Nat} (M : Nat)
    (two : 2 ∈ D) (three : 3 ∈ D)
    (zero : ZeroLaw D g step) (hg : ∀ n, g (n+1) = step (n+1) (g n))
    (safe : ∀ (c k : Nat), (c,k) ∈
      ([(630,17),(630,19),(1260,31),(3780,87),(3780,89),(3780,96),
        (3780,111),(3780,114)] : List (Nat × Nat)) → Protected D (c*M+k)) :
    ∃ t, t ∈ ([86,89,95,96,110,111,113,114] : List Nat) ∧ g (3780*M+t) = 0 := by
  have h17 := protected_zero_rule (n := (630*M+17)) (by omega) two three (safe 630 17 (by decide)) zero hg
  simp only [show (630*M+17)-1 = 630*M+16 by omega,
    show ¬ 2 ∣ (630*M+17) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show ¬ 3 ∣ (630*M+17) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h17
  have h19 := protected_zero_rule (n := (630*M+19)) (by omega) two three (safe 630 19 (by decide)) zero hg
  simp only [show (630*M+19)-1 = 630*M+18 by omega,
    show ¬ 2 ∣ (630*M+19) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show ¬ 3 ∣ (630*M+19) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h19
  have h31 := protected_zero_rule (n := (1260*M+31)) (by omega) two three (safe 1260 31 (by decide)) zero hg
  simp only [show (1260*M+31)-1 = 1260*M+30 by omega,
    show ¬ 2 ∣ (1260*M+31) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show ¬ 3 ∣ (1260*M+31) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h31
  have h87 := protected_zero_rule (n := (3780*M+87)) (by omega) two three (safe 3780 87 (by decide)) zero hg
  simp only [show (3780*M+87)-1 = 3780*M+86 by omega,
    show ¬ 2 ∣ (3780*M+87) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show 3 ∣ (3780*M+87) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show (3780*M+87)/3 = 1260*M+29 by omega,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h87
  have h89 := protected_zero_rule (n := (3780*M+89)) (by omega) two three (safe 3780 89 (by decide)) zero hg
  simp only [show (3780*M+89)-1 = 3780*M+88 by omega,
    show ¬ 2 ∣ (3780*M+89) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show ¬ 3 ∣ (3780*M+89) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h89
  have h96 := protected_zero_rule (n := (3780*M+96)) (by omega) two three (safe 3780 96 (by decide)) zero hg
  simp only [show (3780*M+96)-1 = 3780*M+95 by omega,
    show 2 ∣ (3780*M+96) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show (3780*M+96)/2 = 1890*M+48 by omega,
    show 3 ∣ (3780*M+96) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show (3780*M+96)/3 = 1260*M+32 by omega,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h96
  have h111 := protected_zero_rule (n := (3780*M+111)) (by omega) two three (safe 3780 111 (by decide)) zero hg
  simp only [show (3780*M+111)-1 = 3780*M+110 by omega,
    show ¬ 2 ∣ (3780*M+111) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show 3 ∣ (3780*M+111) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show (3780*M+111)/3 = 1260*M+37 by omega,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h111
  have h114 := protected_zero_rule (n := (3780*M+114)) (by omega) two three (safe 3780 114 (by decide)) zero hg
  simp only [show (3780*M+114)-1 = 3780*M+113 by omega,
    show 2 ∣ (3780*M+114) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show (3780*M+114)/2 = 1890*M+57 by omega,
    show 3 ∣ (3780*M+114) by rw [Nat.dvd_iff_mod_eq_zero]; omega,
    show (3780*M+114)/3 = 1260*M+38 by omega,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h114
  have h38 : g (1260*M+37) = 0 → g (1260*M+38) ≠ 0 := by
    intro hz
    have h := subtract_edge zero hg hz
    simpa only [show 1260*M+37+1 = 1260*M+38 by omega] using h
  have h87edge : g (3780*M+88) = 0 → g (3780*M+87) ≠ 0 := by
    intro hz hp
    exact subtract_edge zero hg hp hz
  have h19edge : g (1890*M+57) = 0 → g (630*M+19) ≠ 0 := by
    intro hz hp
    exact divide_edge (n := 1890*M+57) (e := 3) (by omega) zero hg three
      (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
      (by simpa only [show (1890*M+57)/3 = 630*M+19 by omega] using hp) hz
  have h30 : g (1260*M+29) = 0 → g (1260*M+30) ≠ 0 := by
    intro hz
    exact subtract_edge zero hg hz
  have h32 : g (1260*M+31) = 0 → g (1260*M+32) ≠ 0 := by
    intro hz
    exact subtract_edge zero hg hz
  have h17edge : g (630*M+18) = 0 → g (630*M+17) ≠ 0 := by
    intro hz hp
    exact subtract_edge zero hg hp hz
  have h16 : g (1890*M+48) = 0 → g (630*M+16) ≠ 0 := by
    intro hz hp
    exact divide_edge (n := 1890*M+48) (e := 3) (by omega) zero hg three
      (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
      (by simpa only [show (1890*M+48)/3 = 630*M+16 by omega] using hp) hz
  exact zero_candidate g M (by simpa using h89) h111 h38 h87edge
    (by simpa only [and_comm (a := g (1890*M+57) ≠ 0) (b := g (1260*M+38) ≠ 0)] using h114)
    h19edge (by simpa using h19) h87 h30 (by simpa using h31) h32 h17edge
    (by simpa only [and_comm (a := g (1890*M+48) ≠ 0) (b := g (1260*M+32) ≠ 0)] using h96)
    h16 (by simpa using h17)

/-- A progression carrying the fixed certificate produces a uniform
bound for all seeds, not just convergence at tested heap sizes. -/
theorem protected_progression_converges {D : List Nat} {g f : Nat → Nat}
    {step : Nat → Nat → Nat} {s M0 P : Nat}
    (h0 : M0 < P) (two : 2 ∈ D) (three : 3 ∈ D)
    (mex : ∀ n a, 0 < n → IsMex D g n a (step n a))
    (hg : ∀ n, g (n+1) = step (n+1) (g n))
    (hf : ∀ n, s ≤ n → f (n+1) = step (n+1) (f n))
    (localSafe : ∀ j (c k : Nat), (c,k) ∈
      ([(630,17),(630,19),(1260,31),(3780,87),(3780,89),(3780,96),
        (3780,111),(3780,114)] : List (Nat × Nat)) →
      Protected D (c*(M0+j*P)+k))
    (resetSafe : ∀ j t, t ∈ ([86,89,95,96,110,111,113,114] : List Nat) →
      Bottleneck D (2*(3780*(M0+j*P)+t)+1)) :
    ∃ n, s < n ∧ n ≤ s+7560*P+57 ∧ ∀ j, f (n+j) = g (n+j) := by
  have zero := zeroLaw_of_mex mex
  have select : ∃ j, s < 7560*(M0+j*P)+172 ∧
      7560*(M0+j*P)+172 ≤ s+7560*P := by
    by_cases early : s < 7560*M0+172
    · by_cases veryEarly : 7560*M0+172 ≤ s+7560*P
      · exact ⟨0, by simpa using early, by simpa using veryEarly⟩
      · -- Since M0<P and 172<7560, this bound holds even at seed zero.
        omega
    let diff := s-(7560*M0+172)
    let gap := 7560*P
    let j := diff/gap+1
    have pos : 0 < gap := by dsimp [gap]; omega
    have below : diff < j*gap := by
      exact (Nat.div_lt_iff_lt_mul pos).mp (by dsimp [j]; omega)
    have above : j*gap ≤ diff+gap := by
      have h := Nat.div_mul_le_self diff gap
      dsimp [j]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have widen : 7560*(M0+j*P)+172 = (7560*M0+172)+j*gap := by
      simp only [Nat.mul_add]
      dsimp [gap]
      ac_rfl
    refine ⟨j, ?_, ?_⟩ <;> rw [widen] <;> dsimp [diff, gap] at * <;> omega
  obtain ⟨j, lo, hi⟩ := select
  obtain ⟨t, ht, hz⟩ := protected_candidate (M0+j*P) two three zero hg (localSafe j)
  have ends : 86 ≤ t ∧ t ≤ 114 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    omega
  let b := 3780*(M0+j*P)+t
  have hb : s < 2*b := by dsimp [b]; omega
  refine ⟨2*b+1, by omega, ?_, reset_from_zero (by decide) two hz hb zero hg hf (resetSafe j t ht)⟩
  dsimp [b]
  omega

end IMarkNine
