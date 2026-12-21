import Init

/-!
# Two marks per toroidal line

A board is represented by a list of points. The lower bound even allows repeated
points. A line is a fiber of x, y, x+y or x−y modulo k.
-/

namespace Ku

private def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total f i + f i

private theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem delta (f : Nat → Nat) (v n : Nat) :
    total (fun i => if v = i then f i else 0) n = if v < n then f v else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    by_cases h : v = n
    · subst v; simp
    · simp only [if_neg h]; split <;> split <;> omega

abbrev Board := List (Nat × Nat)

def count (A : Board) (u : Nat × Nat → Nat) (i : Nat) : Nat :=
  (A.map u).count i

private def mass (A : Board) (f : Nat × Nat → Nat) : Nat :=
  (A.map f).sum

private theorem regroup (A : Board) (u : Nat × Nat → Nat) (k : Nat)
    (hu : ∀ p, u p < k) (f : Nat → Nat) :
    total (fun i => count A u i * f i) k = mass A (fun p => f (u p)) := by
  induction A with
  | nil =>
    simp only [count, List.map_nil, List.count_nil, Nat.zero_mul, mass, List.sum_nil]
    clear hu
    induction k with
    | zero => rfl
    | succ n ih => simp [total, ih]
  | cons p A ih =>
    have eq : (fun i => count (p :: A) u i * f i) =
        (fun i => count A u i * f i + (if u p = i then f i else 0)) := by
      funext i
      simp only [count, List.map_cons, List.count_cons, beq_iff_eq, Nat.add_mul]
      split <;> simp
    rw [eq, total_add, delta, if_pos (hu p), ih]
    simp [mass, Nat.add_comm]

private theorem flat (f : Nat → Nat) (k : Nat) (hf : ∀ i, i < k → 2 ≤ f i)
    (w : Nat → Nat) :
    total (fun i => f i * w i) k =
      2 * total w k + total (fun i => (f i - 2) * w i) k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [total, ih (fun i hi => hf i (by omega)), total, total]
    have h := congrArg (· * w n) (Nat.add_sub_of_le (hf n (by omega)))
    simp only [Nat.add_mul] at h
    rw [Nat.mul_add]; omega

private theorem oneExtra (f : Nat → Nat) (k : Nat) (h : total f k ≤ 1) :
    total (fun i => f i * (i*i)) k =
      total (fun i => f i * i) k * total (fun i => f i * i) k ∧
    (total f k = 0 → total (fun i => f i * i) k = 0) := by
  induction k with
  | zero => simp [total]
  | succ n ih =>
    rw [total] at h
    obtain ⟨hs, hz⟩ := ih (by omega)
    rw [total, total, total, hs]
    by_cases he : f n = 0
    · simp [he]; exact hz
    · have ho : f n = 1 := by omega
      simp [ho, hz (by omega)]

private def R (k : Nat) := total (fun i => i) k
private def S (k : Nat) := total (fun i => i*i) k

private theorem sums (k : Nat) :
    2 * R k + k = k*k ∧ 6 * S k + 3 * (k*k) = 2 * (k*k*k) + k := by
  unfold R S
  induction k with
  | zero => decide
  | succ k ih =>
    rw [total, total]
    simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

private theorem moment (A : Board) (u : Nat × Nat → Nat) (k : Nat)
    (hu : ∀ p, u p < k) (hc : ∀ i, i < k → 2 ≤ count A u i)
    (hs : A.length ≤ 2*k+1) :
    ∃ a, mass A u = 2 * R k + a ∧
      mass A (fun p => u p * u p) = 2 * S k + a*a := by
  have ht := (flat (count A u) k hc (fun _ => 1)).symm.trans (regroup A u k hu _)
  have ones (n : Nat) : total (fun _ => 1) n = n := by
    induction n <;> simp_all only [total]
  have ones' (B : Board) : mass B (fun _ => 1) = B.length := by
    induction B <;> simp_all [mass, Nat.add_comm]
  simp only [Nat.mul_one, ones, ones'] at ht
  have he := (oneExtra (fun i => count A u i - 2) k (by omega)).1
  refine ⟨total (fun i => (count A u i - 2)*i) k, ?_, ?_⟩
  · exact (regroup A u k hu (fun i => i)).symm.trans (flat _ k hc _)
  · rw [← he]
    exact (regroup A u k hu (fun i => i*i)).symm.trans (flat _ k hc _)

private def E (k a b : Nat) : Prop := a % k = b % k

private theorem E.refl (k a : Nat) : E k a a := rfl

private theorem E.rev {k a b : Nat} (h : E k a b) : E k b a := Eq.symm h

private theorem E.chain {k a b c : Nat} (h : E k a b) (g : E k b c) : E k a c :=
  Eq.trans h g

private theorem E.add {k a b c d : Nat} (h : E k a b) (g : E k c d) :
    E k (a+c) (b+d) := by
  unfold E at *
  rw [Nat.add_mod, h, g, ← Nat.add_mod]

private theorem E.sq {k a b : Nat} (h : E k a b) : E k (a*a) (b*b) := by
  unfold E at *
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem E.twice {k a b : Nat} (h : E k a b) : E k (2*a) (2*b) := by
  rw [Nat.two_mul, Nat.two_mul]; exact h.add h

private theorem E.cancel {k a b c : Nat} (h : E k (a+c) (b+c)) (hk : 0 < k) :
    E k a b := by
  have h' := h.add (E.refl k (k - c % k))
  unfold E at h'
  have reduce (x : Nat) : (x+c+(k-c%k))%k = x%k := by
    rw [Nat.add_assoc, Nat.add_mod, ← Nat.mod_add_mod c k (k-c%k)]
    rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt c hk))]; simp
  rw [reduce, reduce] at h'
  exact h'

private theorem parallelogram {k x y s d : Nat} (hp : E k s (x+y))
    (hm : E k (d+y) x) : E k (s*s+d*d) (2*(x*x)+2*(y*y)) := by
  have h := (hp.chain (hm.rev.add (E.refl k y))).sq.add (E.refl k (d*d))
  have alg : (d+y+y)*(d+y+y)+d*d = 2*((d+y)*(d+y))+2*(y*y) := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  rw [alg] at h
  exact h.chain (hm.sq.twice.add (E.refl k _))

def X (k : Nat) (p : Nat × Nat) := p.1 % k
def Y (k : Nat) (p : Nat × Nat) := p.2 % k
def P (k : Nat) (p : Nat × Nat) := (X k p + Y k p) % k
def D (k : Nat) (p : Nat × Nat) := (X k p + k - Y k p) % k

private theorem relations (A : Board) (k : Nat) (hk : 0 < k) :
    E k (mass A (P k)) (mass A (X k) + mass A (Y k)) ∧
    E k (mass A (D k) + mass A (Y k)) (mass A (X k)) ∧
    E k (mass A (fun p => P k p * P k p) + mass A (fun p => D k p * D k p))
        (2 * mass A (fun p => X k p * X k p) + 2 * mass A (fun p => Y k p * Y k p)) := by
  induction A with
  | nil => simp [E, mass]
  | cons p A ih =>
    have hp : E k (P k p) (X k p + Y k p) := Nat.mod_mod _ _
    have hm : E k (D k p + Y k p) (X k p) := by
      have hy : Y k p < k := Nat.mod_lt _ hk
      unfold E D
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right]
    obtain ⟨h1,h2,h3⟩ := ih
    have a := hp.add h1
    have b := hm.add h2
    have c := (parallelogram hp hm).add h3
    simp only [mass, List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] at a b c ⊢
    exact ⟨a,b,c⟩

private theorem impossible (k : Nat) (hk : 0 < k) (h3 : 3 ∣ k)
    (h : E k (4 * S k) 0) : False := by
  unfold E at h
  rw [Nat.zero_mod] at h
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
  have hm := (sums k).2
  have eq : k * (3*t + 6*k) = k * (4*(k*k) + 2) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm k 3, Nat.mul_left_comm k 6,
      Nat.mul_left_comm k 4, ← Nat.mul_assoc k k k, Nat.mul_two]
    omega
  have ht' := Nat.mul_left_cancel hk eq
  obtain ⟨m,hm'⟩ := h3
  have hm'' : k*k = 3*(m*k) := by rw [← Nat.mul_assoc, ← hm']
  rw [hm''] at ht'
  omega

/-- At least two marked points in each line of each of the four directions. -/
def Covers (k : Nat) (A : Board) : Prop :=
  (∀ i, i < k → 2 ≤ count A (X k) i) ∧
  (∀ i, i < k → 2 ≤ count A (Y k) i) ∧
  (∀ i, i < k → 2 ≤ count A (P k) i) ∧
  (∀ i, i < k → 2 ≤ count A (D k) i)

/-- The first two moments exclude both 2k and 2k+1 marks. -/
theorem lower (k : Nat) (hk : 0 < k) (h3 : 3 ∣ k) (A : Board)
    (h : Covers k A) : 2*k + 2 ≤ A.length := by
  by_cases hs : A.length ≤ 2*k+1
  · exfalso
    obtain ⟨hx,hy,hp,hd⟩ := h
    obtain ⟨x, x₁, x₂⟩ := moment A (X k) k (fun _ => Nat.mod_lt _ hk) hx hs
    obtain ⟨y, y₁, y₂⟩ := moment A (Y k) k (fun _ => Nat.mod_lt _ hk) hy hs
    obtain ⟨s, s₁, s₂⟩ := moment A (P k) k (fun _ => Nat.mod_lt _ hk) hp hs
    obtain ⟨d, d₁, d₂⟩ := moment A (D k) k (fun _ => Nat.mod_lt _ hk) hd hs
    obtain ⟨a,b,c⟩ := relations A k hk
    rw [s₁, x₁, y₁] at a
    rw [d₁, y₁, x₁] at b
    rw [s₂,d₂,x₂,y₂] at c
    have hr : E k (2 * R k) 0 := by
      have hr' : E k (2 * R k + k) (0 + k) := by
        rw [(sums k).1]; simp [E]
      exact hr'.cancel hk
    have shift (v : Nat) : E k (2 * R k + v) v := by
      simpa only [Nat.zero_add] using hr.add (E.refl k v)
    have p := ((shift s).rev.chain a).chain ((shift x).add (shift y))
    have m := (((shift d).add (shift y)).rev.chain b).chain (shift x)
    have z := parallelogram p m
    have t : E k (4*S k+(s*s+d*d)) (8*S k+(2*(x*x)+2*(y*y))) := by
      rw [Nat.mul_add, Nat.mul_add 2 (2*S k) (y*y)] at c
      rw [show 4*S k+(s*s+d*d) = 2*S k+s*s+(2*S k+d*d) by omega,
          show 8*S k+(2*(x*x)+2*(y*y)) =
            2*(2*S k)+2*(x*x)+(2*(2*S k)+2*(y*y)) by omega]
      exact c
    have u := ((E.refl k (4*S k)).add z.rev).chain t
    have v := u.cancel hk
    have w : E k (4*S k + 4*S k) (0 + 4*S k) := by
      rw [show 4*S k + 4*S k = 8*S k by omega, Nat.zero_add]
      exact v.rev
    exact impossible k hk h3 (w.cancel hk)
  · omega

/-- Ku, Conjecture 5.3: no board has precisely two marks in every line. -/
theorem no_exact (k : Nat) (hk : 0 < k) (h3 : 3 ∣ k) (A : Board)
    (hx : ∀ i, i < k → count A (X k) i = 2)
    (hy : ∀ i, i < k → count A (Y k) i = 2)
    (hp : ∀ i, i < k → count A (P k) i = 2)
    (hd : ∀ i, i < k → count A (D k) i = 2) : False := by
  have h := lower k hk h3 A ⟨fun i hi => Nat.le_of_eq (hx i hi).symm,
    fun i hi => Nat.le_of_eq (hy i hi).symm, fun i hi => Nat.le_of_eq (hp i hi).symm,
    fun i hi => Nat.le_of_eq (hd i hi).symm⟩
  have ht := regroup A (X k) k (fun _ => Nat.mod_lt _ hk) (fun _ => 1)
  have len (B : Board) : mass B (fun _ => 1) = B.length := by
    induction B <;> simp_all [mass, Nat.add_comm]
  have eq (n : Nat) (hn : n ≤ k) : total (count A (X k)) n = 2*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total, ih (by omega), hx n hn]; omega
  simp only [Nat.mul_one, len, eq k (Nat.le_refl k)] at ht
  omega

/-- Fourteen distinct points on the 6×6 torus. -/
def six : Board :=
  [(0,0),(0,1),(0,2),(0,3), (1,0),(1,1), (2,3),(2,4),
   (3,1),(3,5), (4,1),(4,2), (5,4),(5,5)]

private theorem six_all (u : Nat × Nat → Nat)
    (h : ∀ i : Fin 6, 2 ≤ count six u i.val) :
    ∀ i, i < 6 → 2 ≤ count six u i := fun i hi => h ⟨i,hi⟩

/-- Counterexample to Ku, Conjecture 5.4. The lower bound is sharp at k=6. -/
theorem six_witness : six.Nodup ∧ (∀ p ∈ six, p.1 < 6 ∧ p.2 < 6) ∧
    six.length = 2*6+2 ∧ Covers 6 six := by
  refine ⟨by decide, by decide, rfl, ?_, ?_, ?_, ?_⟩ <;> apply six_all <;> decide

theorem six_minimum : (∀ A, Covers 6 A → 14 ≤ A.length) ∧
    (∃ A, A.Nodup ∧ (∀ p ∈ A, p.1 < 6 ∧ p.2 < 6) ∧ A.length = 14 ∧ Covers 6 A) :=
  ⟨lower 6 (by decide) (by decide), six, six_witness⟩

end Ku

#print axioms Ku.no_exact
#print axioms Ku.lower
#print axioms Ku.six_minimum
