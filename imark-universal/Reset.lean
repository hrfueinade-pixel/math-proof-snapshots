import Init

namespace IMarkReset

def Bottleneck (D : List Nat) (n : Nat) : Prop :=
  ∀ e, e ∈ D → ¬ e ∣ n

def DivHasZero (D : List Nat) (g : Nat → Nat) (n : Nat) : Prop :=
  ∃ e, e ∈ D ∧ e ∣ n ∧ g (n / e) = 0

/-- This is the zero test for a mex update at positive position n.
The first input is the guessed value of the subtraction follower. -/
def ZeroLaw (D : List Nat) (g : Nat → Nat) (step : Nat → Nat → Nat) : Prop :=
  ∀ n a, 0 < n → (step n a = 0 ↔ a ≠ 0 ∧ ¬ DivHasZero D g n)

/-- Legal values by subtracting one or taking an exact division. -/
def Seen (D : List Nat) (g : Nat → Nat) (n a x : Nat) : Prop :=
  x = a ∨ ∃ e, e ∈ D ∧ e ∣ n ∧ x = g (n / e)

/-- A mex is absent and every smaller value is present. -/
def IsMex (D : List Nat) (g : Nat → Nat) (n a x : Nat) : Prop :=
  ¬ Seen D g n a x ∧ ∀ y, y < x → Seen D g n a y

theorem zeroLaw_of_mex {D : List Nat} {g : Nat → Nat} {step : Nat → Nat → Nat}
    (mex : ∀ n a, 0 < n → IsMex D g n a (step n a)) :
    ZeroLaw D g step := by
  intro n a hn
  have h := mex n a hn
  have seen : Seen D g n a 0 ↔ a = 0 ∨ DivHasZero D g n := by
    constructor
    · intro hs
      rcases hs with ha | ⟨e, he, hd, hz⟩
      · exact Or.inl ha.symm
      · exact Or.inr ⟨e, he, hd, hz.symm⟩
    · intro hs
      rcases hs with ha | ⟨e, he, hd, hz⟩
      · exact Or.inl ha.symm
      · exact Or.inr ⟨e, he, hd, hz.symm⟩
  constructor
  · intro hz
    have absent := h.1
    rw [hz, seen] at absent
    exact ⟨fun ha => absent (Or.inl ha), fun hd => absent (Or.inr hd)⟩
  · rintro ⟨ha, hd⟩
    apply Classical.byContradiction
    intro hz
    rcases seen.mp (h.2 0 (by omega)) with hh | hh
    · exact ha hh
    · exact hd hh

theorem noDivisionZero {D : List Nat} {g : Nat → Nat} {n : Nat}
    (hn : Bottleneck D n) : ¬ DivHasZero D g n := by
  rintro ⟨e, he, hd, _⟩
  exact hn e he hd

/-- A known zero division follower followed by a subtraction-only
position forces every guess to agree from the next position onward. -/
theorem reset_from_zero {D : List Nat} {g f : Nat → Nat}
    {step : Nat → Nat → Nat} {s d b : Nat}
    (zd : 0 < d) (hd : d ∈ D) (hb : g b = 0) (hsb : s < d*b)
    (zero : ZeroLaw D g step)
    (hg : ∀ n, g (n+1) = step (n+1) (g n))
    (hf : ∀ n, s ≤ n → f (n+1) = step (n+1) (f n))
    (hbott : Bottleneck D (d*b+1)) :
    ∀ j, f (d*b+1+j) = g (d*b+1+j) := by
  have div : DivHasZero D g (d*b) :=
    ⟨d, hd, ⟨b, rfl⟩, by simpa [Nat.mul_div_cancel_left b zd] using hb⟩
  have nz (a : Nat) : step (d*b) a ≠ 0 := by
    intro h
    exact ((zero (d*b) a (by omega)).1 h).2 div
  have gn : g (d*b) ≠ 0 := by
    have h := hg (d*b-1)
    rw [show d*b-1+1 = d*b by omega] at h
    rw [h]
    exact nz _
  have fn : f (d*b) ≠ 0 := by
    have h := hf (d*b-1) (by omega)
    rw [show d*b-1+1 = d*b by omega] at h
    rw [h]
    exact nz _
  intro j
  induction j with
  | zero =>
    rw [Nat.add_zero, hf (d*b) (by omega), hg (d*b)]
    rw [(zero _ _ (by omega)).2 ⟨fn, noDivisionZero hbott⟩,
        (zero _ _ (by omega)).2 ⟨gn, noDivisionZero hbott⟩]
  | succ j ih =>
    rw [Nat.add_succ, hf _ (by omega), hg, ih]

theorem reset_pair {D : List Nat} {g f : Nat → Nat}
    {step : Nat → Nat → Nat} {s k d : Nat}
    (zd : 0 < d) (hd : d ∈ D) (hs : s < d*k)
    (zero : ZeroLaw D g step)
    (hg : ∀ n, g (n+1) = step (n+1) (g n))
    (hf : ∀ n, s ≤ n → f (n+1) = step (n+1) (f n))
    (hpre : Bottleneck D (k+1))
    (hk : Bottleneck D (d*k+1))
    (hk1 : Bottleneck D (d*(k+1)+1)) :
    ∃ t, s < t ∧ t ≤ d*(k+1)+1 ∧ ∀ j, f (t+j) = g (t+j) := by
  have p : g k = 0 ∨ g (k+1) = 0 := by
    by_cases h : g k = 0
    · exact Or.inl h
    · exact Or.inr ((hg k).trans ((zero (k+1) (g k) (by omega)).2
          ⟨h, noDivisionZero hpre⟩))
  have he : d*(k+1) = d*k+d := by simp [Nat.mul_add]
  rcases p with p | p
  · exact ⟨d*k+1, by omega, by omega, reset_from_zero zd hd p hs zero hg hf hk⟩
  · exact ⟨d*(k+1)+1, by omega, Nat.le_refl _, reset_from_zero zd hd p (by omega) zero hg hf hk1⟩

/-- A single successful residue yields an explicit bound from any seed.
The three bottlenecks transfer because P is divisible by each legal divisor. -/
theorem uniform_at_residue {D : List Nat} {g f : Nat → Nat}
    {step : Nat → Nat → Nat} {s d P a : Nat}
    (zd : 0 < d) (hd : d ∈ D) (hp : 0 < P) (ha : a < P)
    (period : ∀ e, e ∈ D → e ∣ P)
    (hpre : Bottleneck D (a+1))
    (hk : Bottleneck D (d*a+1))
    (hk1 : Bottleneck D (d*(a+1)+1))
    (mex : ∀ n v, 0 < n → IsMex D g n v (step n v))
    (hg : ∀ n, g (n+1) = step (n+1) (g n))
    (hf : ∀ n, s ≤ n → f (n+1) = step (n+1) (f n)) :
    ∃ t, s < t ∧ t ≤ s + d*P+d+1 ∧ ∀ j, f (t+j) = g (t+j) := by
  have run (k : Nat) (hs : s < d*k) (hb : d*k ≤ s + d*P)
      (pre : Bottleneck D (k+1)) (atK : Bottleneck D (d*k+1))
      (after : Bottleneck D (d*(k+1)+1)) :
      ∃ t, s < t ∧ t ≤ s + d*P+d+1 ∧ ∀ j, f (t+j) = g (t+j) := by
    obtain ⟨t, hts, ht, hall⟩ :=
      reset_pair zd hd hs (zeroLaw_of_mex mex) hg hf pre atK after
    have he : d*(k+1) = d*k+d := by simp [Nat.mul_add]
    exact ⟨t, hts, by omega, hall⟩
  by_cases hs : s < d*a
  · have h := Nat.mul_le_mul_left d (Nat.le_of_lt ha)
    exact run a hs (by omega) hpre hk hk1
  let q := (s-d*a)/(d*P)
  let w := (q+1)*P
  have shift : d*w = (q+1)*(d*P) := by dsimp [w]; ac_rfl
  have lo : s-d*a < d*w := by
    rw [shift]
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos zd hp)).mp (by
      change q < q+1
      omega)
  have hi : d*w ≤ s-d*a + d*P := by
    have hh := Nat.div_mul_le_self (s-d*a) (d*P)
    change q*(d*P) ≤ s-d*a at hh
    rw [shift, Nat.add_mul, Nat.one_mul]
    omega
  have divW (e : Nat) (he : e ∈ D) : e ∣ w := by
    obtain ⟨b, h⟩ := period e he
    exact ⟨(q+1)*b, by dsimp [w]; rw [h]; ac_rfl⟩
  have divDW (e : Nat) (he : e ∈ D) : e ∣ d*w := by
    obtain ⟨b, h⟩ := divW e he
    exact ⟨d*b, by rw [h]; ac_rfl⟩
  have transfer {u v : Nat} (h : Bottleneck D u)
      (dv : ∀ e, e ∈ D → e ∣ v) : Bottleneck D (u+v) :=
    fun e he huv => h e he ((Nat.dvd_add_iff_left (dv e he)).mpr huv)
  have hs' : d*a ≤ s := Nat.le_of_not_gt hs
  have hsEq : d*a + (s-d*a) = s := Nat.add_sub_of_le hs'
  refine run (a+w) ?_ ?_ ?_ ?_ ?_
  · rw [Nat.mul_add, ← hsEq]
    exact Nat.add_lt_add_left lo _
  · rw [Nat.mul_add]
    calc
      d*a+d*w ≤ d*a+(s-d*a+d*P) := Nat.add_le_add_left hi _
      _ = s+d*P := by rw [← Nat.add_assoc, hsEq]
  · rw [show a+w+1 = a+1+w by omega]
    exact transfer hpre divW
  · rw [show d*(a+w)+1 = d*a+1+d*w by rw [Nat.mul_add]; omega]
    exact transfer hk divDW
  · rw [show d*(a+w+1)+1 = d*(a+1)+1+d*w by
      rw [show a+w+1 = (a+1)+w by omega, Nat.mul_add]; omega]
    exact transfer hk1 divDW

/-- An accessible case of uniform convergence: at residue zero, the
only nontrivial divisibility exclusion is that of d+1. P can be the lcm
or the product of the legal divisors. -/
theorem uniform_at_zero {D : List Nat} {g f : Nat → Nat}
    {step : Nat → Nat → Nat} {s d P : Nat}
    (zd : 0 < d) (hd : d ∈ D) (hp : 0 < P)
    (period : ∀ e, e ∈ D → e ∣ P)
    (one : Bottleneck D 1) (after : Bottleneck D (d+1))
    (mex : ∀ n a, 0 < n → IsMex D g n a (step n a))
    (hg : ∀ n, g (n+1) = step (n+1) (g n))
    (hf : ∀ n, s ≤ n → f (n+1) = step (n+1) (f n)) :
    ∃ t, s < t ∧ t ≤ s + d*P+d+1 ∧ ∀ j, f (t+j) = g (t+j) := by
  apply uniform_at_residue (a := 0) zd hd hp hp period
  · simpa using one
  · simpa using one
  · simpa using after
  · exact mex
  · exact hg
  · exact hf

end IMarkReset
