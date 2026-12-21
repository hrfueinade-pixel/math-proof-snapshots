import EasyStride
open IMarkReset IMarkNine IMarkCRT

namespace IMarkStride

theorem protected_stride_rule {D : List Nat} {g : Nat → Nat}
    {step : Nat → Nat → Nat} {n s : Nat} (hn : s ≤ n)
    (two : 2 ∈ D) (three : 3 ∈ D) (h : Protected D n)
    (zero : ZeroLaw D g step) (hg : ∀ n, s ≤ n → g n = step n (g (n-s)))
    (hs : 0 < s) :
    g n = 0 ↔
      g (n-s) ≠ 0 ∧ ¬ ((2 ∣ n ∧ g (n/2) = 0) ∨ (3 ∣ n ∧ g (n/3) = 0)) := by
  rw [hg n hn, zero n _ (by omega), exact_divisions two three h]

theorem subtract_stride_edge {D : List Nat} {g : Nat → Nat}
    {step : Nat → Nat → Nat} {n s : Nat} (hs : 0 < s)
    (zero : ZeroLaw D g step) (hg : ∀ n, s ≤ n → g n = step n (g (n-s)))
    (prev : g n = 0) : g (n+s) ≠ 0 := by
  rw [hg (n+s) (by omega), show n+s-s=n by omega]
  intro h
  exact ((zero _ _ (by omega)).mp h).1 prev

theorem divide_stride_edge {D : List Nat} {g : Nat → Nat}
    {step : Nat → Nat → Nat} {e n s : Nat} (hn : s ≤ n)
    (zero : ZeroLaw D g step) (hg : ∀ n, s ≤ n → g n = step n (g (n-s)))
    (he : e ∈ D) (hd : e ∣ n) (hz : g (n/e) = 0) (hs : 0 < s) :
    g n ≠ 0 := by
  rw [hg n hn]
  intro h
  exact ((zero _ _ (by omega)).mp h).2 ⟨e,he,hd,hz⟩

private theorem calc1 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (6*A+17*s)-s = 6*A+16*s := by
  omega

private theorem calc2 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : ¬ 2 ∣ (6*A+17*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 6 A, Nat.mul_mod 17 s]
  omega

private theorem calc3 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : ¬ 3 ∣ (6*A+17*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 6 A, Nat.mul_mod 17 s]
  omega

private theorem calc4 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (6*A+19*s)-s = 6*A+18*s := by
  omega

private theorem calc5 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : ¬ 2 ∣ (6*A+19*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 6 A, Nat.mul_mod 19 s]
  omega

private theorem calc6 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : ¬ 3 ∣ (6*A+19*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 6 A, Nat.mul_mod 19 s]
  omega

private theorem calc7 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (12*A+31*s)-s = 12*A+30*s := by
  omega

private theorem calc8 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : ¬ 2 ∣ (12*A+31*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 12 A, Nat.mul_mod 31 s]
  omega

private theorem calc9 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : ¬ 3 ∣ (12*A+31*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 12 A, Nat.mul_mod 31 s]
  omega

private theorem calc10 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+87*s)-s = 36*A+86*s := by
  omega

private theorem calc11 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : ¬ 2 ∣ (36*A+87*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 36 A, Nat.mul_mod 87 s]
  omega

private theorem calc12 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 3 ∣ (36*A+87*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 36 A, Nat.mul_mod 87 s]
  omega

private theorem calc13 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+87*s)/3 = 12*A+29*s := by
  omega

private theorem calc14 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+89*s)-s = 36*A+88*s := by
  omega

private theorem calc15 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : ¬ 2 ∣ (36*A+89*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 36 A, Nat.mul_mod 89 s]
  omega

private theorem calc16 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : ¬ 3 ∣ (36*A+89*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 36 A, Nat.mul_mod 89 s]
  omega

private theorem calc17 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+96*s)-s = 36*A+95*s := by
  omega

private theorem calc18 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 2 ∣ (36*A+96*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 36 A, Nat.mul_mod 96 s]
  omega

private theorem calc19 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+96*s)/2 = 18*A+48*s := by
  omega

private theorem calc20 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 3 ∣ (36*A+96*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 36 A, Nat.mul_mod 96 s]
  omega

private theorem calc21 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+96*s)/3 = 12*A+32*s := by
  omega

private theorem calc22 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+111*s)-s = 36*A+110*s := by
  omega

private theorem calc23 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : ¬ 2 ∣ (36*A+111*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 36 A, Nat.mul_mod 111 s]
  omega

private theorem calc24 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 3 ∣ (36*A+111*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 36 A, Nat.mul_mod 111 s]
  omega

private theorem calc25 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+111*s)/3 = 12*A+37*s := by
  omega

private theorem calc26 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+114*s)-s = 36*A+113*s := by
  omega

private theorem calc27 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 2 ∣ (36*A+114*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 36 A, Nat.mul_mod 114 s]
  omega

private theorem calc28 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+114*s)/2 = 18*A+57*s := by
  omega

private theorem calc29 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 3 ∣ (36*A+114*s) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod 36 A, Nat.mul_mod 114 s]
  omega

private theorem calc30 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (36*A+114*s)/3 = 12*A+38*s := by
  omega

private theorem calc31 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 12*A+37*s+s = 12*A+38*s := by
  omega

private theorem calc32 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 36*A+87*s+s = 36*A+88*s := by
  omega

private theorem calc33 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (18*A+57*s)/3 = 6*A+19*s := by
  omega

private theorem calc34 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 12*A+29*s+s = 12*A+30*s := by
  omega

private theorem calc35 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 12*A+31*s+s = 12*A+32*s := by
  omega

private theorem calc36 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 6*A+17*s+s = 6*A+18*s := by
  omega

private theorem calc37 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : (18*A+48*s)/3 = 6*A+16*s := by
  omega

private theorem calc38 (A s : Nat) (_s2 : s%2 = 1) (_s3 : s%3 ≠ 0) : 3780*1+t-3780 = t := by
  omega

set_option maxHeartbeats 2500000 in
/-- The same 15-inference proof works on the scaled subtraction moves. -/
theorem hard_stride_candidate {D : List Nat} {g : Nat → Nat}
    {step : Nat → Nat → Nat} {s : Nat} (A : Nat) (hs : 0 < s)
    (s2 : s%2 = 1) (s3 : s%3 ≠ 0)
    (two : 2 ∈ D) (three : 3 ∈ D)
    (zero : ZeroLaw D g step) (hg : ∀ n, s ≤ n → g n = step n (g (n-s)))
    (safe : ∀ c k, (c,k) ∈ ([(6,17),(6,19),(12,31),(36,87),(36,89),(36,96),
          (36,111),(36,114)] : List (Nat × Nat)) → Protected D (c*A+k*s)) :
    ∃ t, t ∈ ([86,89,95,96,110,111,113,114] : List Nat) ∧ g (36*A+t*s) = 0 := by
  have h17 := protected_stride_rule (n := (6*A+17*s)) (by omega) two three (safe 6 17 (by decide)) zero hg hs
  simp only [calc1 A s s2 s3,
    calc2 A s s2 s3,
    calc3 A s s2 s3,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h17
  have h19 := protected_stride_rule (n := (6*A+19*s)) (by omega) two three (safe 6 19 (by decide)) zero hg hs
  simp only [calc4 A s s2 s3,
    calc5 A s s2 s3,
    calc6 A s s2 s3,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h19
  have h31 := protected_stride_rule (n := (12*A+31*s)) (by omega) two three (safe 12 31 (by decide)) zero hg hs
  simp only [calc7 A s s2 s3,
    calc8 A s s2 s3,
    calc9 A s s2 s3,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h31
  have h87 := protected_stride_rule (n := (36*A+87*s)) (by omega) two three (safe 36 87 (by decide)) zero hg hs
  simp only [calc10 A s s2 s3,
    calc11 A s s2 s3,
    calc12 A s s2 s3,
    calc13 A s s2 s3,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h87
  have h89 := protected_stride_rule (n := (36*A+89*s)) (by omega) two three (safe 36 89 (by decide)) zero hg hs
  simp only [calc14 A s s2 s3,
    calc15 A s s2 s3,
    calc16 A s s2 s3,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h89
  have h96 := protected_stride_rule (n := (36*A+96*s)) (by omega) two three (safe 36 96 (by decide)) zero hg hs
  simp only [calc17 A s s2 s3,
    calc18 A s s2 s3,
    calc19 A s s2 s3,
    calc20 A s s2 s3,
    calc21 A s s2 s3,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h96
  have h111 := protected_stride_rule (n := (36*A+111*s)) (by omega) two three (safe 36 111 (by decide)) zero hg hs
  simp only [calc22 A s s2 s3,
    calc23 A s s2 s3,
    calc24 A s s2 s3,
    calc25 A s s2 s3,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h111
  have h114 := protected_stride_rule (n := (36*A+114*s)) (by omega) two three (safe 36 114 (by decide)) zero hg hs
  simp only [calc26 A s s2 s3,
    calc27 A s s2 s3,
    calc28 A s s2 s3,
    calc29 A s s2 s3,
    calc30 A s s2 s3,
    true_and,
    false_and,
    or_false,
    false_or,
    not_or] at h114
  have h38 : g (12*A+37*s) = 0 → g (12*A+38*s) ≠ 0 := by
    intro hz
    have h := subtract_stride_edge hs zero hg hz
    simpa only [calc31 A s s2 s3] using h
  have h87edge : g (36*A+88*s) = 0 → g (36*A+87*s) ≠ 0 := by
    intro hz hp
    exact subtract_stride_edge hs zero hg hp (by simpa only [calc32 A s s2 s3] using hz)
  have h19edge : g (18*A+57*s) = 0 → g (6*A+19*s) ≠ 0 := by
    intro hz hp
    exact divide_stride_edge (n := 18*A+57*s) (e := 3) (by omega) zero hg three
      (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
      (by simpa only [calc33 A s s2 s3] using hp) hs hz
  have h30 : g (12*A+29*s) = 0 → g (12*A+30*s) ≠ 0 := by
    intro hz
    simpa only [calc34 A s s2 s3] using (subtract_stride_edge hs zero hg hz)
  have h32 : g (12*A+31*s) = 0 → g (12*A+32*s) ≠ 0 := by
    intro hz
    simpa only [calc35 A s s2 s3] using (subtract_stride_edge hs zero hg hz)
  have h17edge : g (6*A+18*s) = 0 → g (6*A+17*s) ≠ 0 := by
    intro hz hp
    have nh := subtract_stride_edge hs zero hg hp
    apply nh
    simpa only [calc36 A s s2 s3] using hz
  have h16 : g (18*A+48*s) = 0 → g (6*A+16*s) ≠ 0 := by
    intro hz hp
    exact divide_stride_edge (n := 18*A+48*s) (e := 3) (by omega) zero hg three
      (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
      (by simpa only [calc37 A s s2 s3] using hp) hs hz

  let lift (n : Nat) :=
    if 3780 ≤ n then 36*A+(n-3780)*s
    else if 1890 ≤ n then 18*A+(n-1890)*s
    else if 1260 ≤ n then 12*A+(n-1260)*s
    else 6*A+(n-630)*s
  obtain ⟨t,ht,hz⟩ := IMarkNine.zero_candidate (fun n => g (lift n)) 1
    (by simpa [lift] using h89) (by simpa [lift] using h111)
    (by simpa [lift] using h38) (by simpa [lift] using h87edge)
    (by simpa [lift, and_comm (a := g (18*A+57*s) ≠ 0) (b := g (12*A+38*s) ≠ 0)] using h114)
    (by simpa [lift] using h19edge) (by simpa [lift] using h19)
    (by simpa [lift] using h87) (by simpa [lift] using h30)
    (by simpa [lift] using h31) (by simpa [lift] using h32)
    (by simpa [lift] using h17edge)
    (by simpa [lift, and_comm (a := g (18*A+48*s) ≠ 0) (b := g (12*A+32*s) ≠ 0)] using h96)
    (by simpa [lift] using h16) (by simpa [lift] using h17)
  refine ⟨t,ht,?_⟩
  change g (lift (3780*1+t)) = 0 at hz
  have eq : lift (3780*1+t) = 36*A+t*s := by
    unfold lift
    rw [if_pos (by omega), calc38 A s s2 s3]
  rwa [eq] at hz

#print axioms IMarkStride.hard_stride_candidate
end IMarkStride
