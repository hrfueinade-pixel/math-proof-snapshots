import Init

namespace IMarkCRT

/-- Bézout by one Euclidean step. Kept local so this arithmetic layer
does not require Mathlib as a bootstrap dependency. -/
theorem bezout (m n : Nat) : ∃ x y : Int, x*m + y*n = (Nat.gcd m n : Int) := by
  induction m, n using Nat.gcd.induction with
  | H0 n =>
    exact ⟨0, 1, by simp⟩
  | H1 m n _ ih =>
    obtain ⟨x, y, h⟩ := ih
    have hm := congrArg (fun k : Nat => (k : Int)) (Nat.mod_add_div n m)
    change ((n % m + m*(n/m) : Nat) : Int) = n at hm
    rw [Int.ofNat_add, Int.ofNat_mul] at hm
    have hm' : ((n % m : Nat) : Int) = (n : Int)-(m : Int)*(n/m : Nat) := by omega
    rw [hm', Int.mul_sub] at h
    refine ⟨y-x*(n/m : Nat), x, ?_⟩
    rw [Nat.gcd_rec, ← h, Int.sub_mul]
    have e : x*((m : Int)*(n/m : Nat)) = (x*(n/m : Nat))*(m : Int) := by ac_rfl
    rw [e]
    omega

/-- Combine two residues as difference divisibility, over the integers.
Reducing the resulting witness modulo m*n gives a canonical residue. -/
theorem combine (m n : Nat) (coprime : Nat.gcd m n = 1) (a b : Int) :
    ∃ z : Int, (m : Int) ∣ z-a ∧ (n : Int) ∣ z-b := by
  obtain ⟨x, y, hh⟩ := bezout m n
  have h : x*m+y*n = 1 := by simpa [coprime] using hh
  let u := (b-a)*x*m
  refine ⟨a+u, ⟨(b-a)*x, ?_⟩, ⟨-(b-a)*y, ?_⟩⟩
  · have eq : u = (m : Int)*((b-a)*x) := by dsimp [u]; ac_rfl
    omega
  · have h1 : x*m-1 = -(y*n) := by omega
    have h2 : u = (b-a)*(x*m) := by dsimp [u]; ac_rfl
    have h3 : a+u-b = (b-a)*(x*m-1) := by rw [Int.mul_sub, Int.mul_one, ← h2]; omega
    calc
      a+u-b = (b-a)*(x*m-1) := h3
      _ = (b-a)*(-(y*n)) := by rw [h1]
      _ = (n : Int)*(-(b-a)*y) := by simp only [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl

def period : List (Nat × Int) → Nat
  | [] => 1
  | a :: l => a.1 * period l

theorem period_pos {l : List (Nat × Int)} (pos : ∀ a ∈ l, 0 < a.1) :
    0 < period l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    exact Nat.mul_pos (pos a (by simp)) (ih (fun b hb => pos b (by simp [hb])))

theorem dvd_period {l : List (Nat × Int)} {a : Nat × Int} (ha : a ∈ l) :
    a.1 ∣ period l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih ha') _

theorem coprime_period (m : Nat) {l : List (Nat × Int)}
    (h : ∀ a ∈ l, Nat.gcd m a.1 = 1) : Nat.gcd m (period l) = 1 := by
  induction l with
  | nil => simp [period]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    have hd := Nat.gcd_mul_dvd_mul_gcd m a.1 (period l)
    rw [h1, h2, Nat.one_mul, Nat.dvd_one] at hd
    exact hd

/-- CRT for any finite list of pairwise coprime positive moduli, with
residues expressed as divisibility of integer differences. -/
theorem crtList (l : List (Nat × Int))
    (h : l.Pairwise (fun a b => Nat.gcd a.1 b.1 = 1)) :
    ∃ z : Int, ∀ a ∈ l, (a.1 : Int) ∣ z-a.2 := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    obtain ⟨w, hw⟩ := ih tail
    obtain ⟨z, hz, hwz⟩ := combine a.1 (period l)
      (coprime_period a.1 head) a.2 w
    refine ⟨z, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hz
    · have hd : (b.1 : Int) ∣ (period l : Int) := by
        obtain ⟨k, hk⟩ := dvd_period hb'
        exact ⟨(k : Int), by rw [hk, Int.ofNat_mul]⟩
      have addition := Int.dvd_add (Int.dvd_trans hd hwz) (hw b hb')
      have he : z-w+(w-b.2) = z-b.2 := by omega
      rwa [he] at addition

/-- Choose the common solution in [0, product), and keep all congruences
when subsequently adding any multiple of the product. -/
theorem crtProgression (l : List (Nat × Int))
    (pos : ∀ a ∈ l, 0 < a.1)
    (h : l.Pairwise (fun a b => Nat.gcd a.1 b.1 = 1)) :
    ∃ r : Nat, r < period l ∧ ∀ (j : Nat) a, a ∈ l →
      (a.1 : Int) ∣ ((r+j*period l : Nat) : Int)-a.2 := by
  obtain ⟨z, hz⟩ := crtList l h
  let P := period l
  have hp : 0 < P := period_pos pos
  let r := (z % (P : Int)).toNat
  have hr : (r : Int) = z % (P : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hrange := Int.emod_lt_of_pos z (by omega : 0 < (P : Int))
  refine ⟨r, by change r < P; omega, ?_⟩
  intro j a ha
  have hd : (a.1 : Int) ∣ (P : Int) := by
    obtain ⟨k,hk⟩ := dvd_period ha
    exact ⟨(k : Int), by change ((period l : Nat) : Int) = _; rw [hk, Int.ofNat_mul]⟩
  have hm : (P : Int) ∣ (r : Int)-z := by
    rw [hr]
    have h : (P : Int) ∣ z - z % (P : Int) := Int.dvd_sub_of_emod_eq rfl
    have h' := Int.dvd_neg.mpr h
    simpa only [Int.neg_sub] using h'
  have hj : (a.1 : Int) ∣ (j : Int)*P := by
    obtain ⟨k,hk⟩ := hd
    exact ⟨(j : Int)*k, by rw [hk]; ac_rfl⟩
  have hsum := Int.dvd_add (Int.dvd_add (Int.dvd_trans hd hm) (hz a ha)) hj
  rw [Int.ofNat_add, Int.ofNat_mul]
  have he : (r : Int)-z+(z-a.2)+(j : Int)*P = (r : Int)+(j : Int)*P-a.2 := by omega
  rwa [he] at hsum

end IMarkCRT
