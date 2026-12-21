import LargePrime
import CRTCore

namespace IMarkNine
open IMarkCRT

private noncomputable def chosen (p : Nat) : Nat := by
  classical
  exact if h : 17 ≤ p ∧ Atom p
    then Classical.choose (large_avoiding_residue h.2 h.1)
    else 0

private theorem chosen_spec {p : Nat} (h : 17 ≤ p ∧ Atom p) :
    chosen p < p ∧ ∀ c k, (c,k) ∈ forcingForms → ¬ p ∣ c*chosen p+k := by
  rw [chosen,dif_pos h]
  exact Classical.choose_spec (large_avoiding_residue h.2 h.1)

theorem distinct_coprime {p q : Nat} (hp : Atom p) (hq : Atom q)
    (ne : p ≠ q) : Nat.gcd p q = 1 := by
  apply atom_coprime hp
  intro div
  have facts := hq.2 p div
  have two := hp.1
  omega

theorem mem_le_sum {e : Nat} {D : List Nat} (h : e ∈ D) : e ≤ D.sum := by
  induction D with
  | nil => simp at h
  | cons d D ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hh
    · omega
    · have := ih hh
      omega

theorem pairwise_coprime (xs : List Nat) (nd : xs.Nodup)
    (atom : ∀ p ∈ xs, Atom p) : xs.Pairwise (fun a b => Nat.gcd a b = 1) := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨no, nd'⟩ := List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih nd' (fun q hq => atom q (by simp [hq]))⟩
    intro q hq
    exact distinct_coprime (atom p (by simp)) (atom q (by simp [hq])) (fun h => no (h ▸ hq))

theorem nat_mod_of_dvd_int {n r p : Nat} (h : (p : Int) ∣ (n : Int)-(r : Int)) :
    n % p = r % p := by
  have hh := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)
  rw [Int.ofNat_mod_ofNat, Int.ofNat_mod_ofNat] at hh
  omega

theorem affine_mod_eq {n r p c k : Nat} (h : n % p = r % p) :
    (c*n+k) % p = (c*r+k) % p := by
  have hm : (c*n)%p = (c*r)%p := by
    calc
      (c*n)%p = (c%p * (n%p))%p := Nat.mul_mod _ _ _
      _ = (c%p * (r%p))%p := by rw [h]
      _ = (c*r)%p := (Nat.mul_mod _ _ _).symm
  calc
    (c*n+k)%p = ((c*n)%p+k%p)%p := Nat.add_mod _ _ _
    _ = ((c*r)%p+k%p)%p := by rw [hm]
    _ = (c*r+k)%p := (Nat.add_mod _ _ _).symm

/-- Construct the qualifying progression for the hard divisor family. -/
theorem hard_progression (D : List Nat) (positive : ∀ e ∈ D, 0 < e) :
    ∃ M0 P, M0 < P ∧
      (∀ j : Nat, (M0+j*P)%2=1 ∧ (M0+j*P)%11=0 ∧ (M0+j*P)%13=2) ∧
      (∀ j p e c k, 17 ≤ p → Atom p → e ∈ D → p ∣ e →
        (c,k) ∈ forcingForms → ¬ p ∣ c*(M0+j*P)+k) := by
  classical
  let ps := (List.range (D.sum+1)).filter (fun p => decide (17 ≤ p ∧ Atom p))
  let f (p : Nat) : Nat × Int := (p, chosen p)
  let baseMods : List (Nat × Int) := [(2,1),(11,0),(13,2)]
  let L := baseMods ++ ps.map f
  have atom (p : Nat) (h : p ∈ ps) : 17 ≤ p ∧ Atom p := by
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have nd : ps.Nodup := List.Pairwise.filter _ List.nodup_range
  have pos : ∀ a ∈ L, 0 < a.1 := by
    intro a ha
    rcases List.mem_append.mp ha with hp | hp
    · simp only [baseMods, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl <;> decide
    · obtain ⟨p,hpMem,rfl⟩ := List.mem_map.mp hp
      exact Nat.lt_of_lt_of_le (by decide) (atom p hpMem).1
  have pairs : L.Pairwise (fun a b => Nat.gcd a.1 b.1 = 1) := by
    rw [show L = baseMods ++ ps.map f from rfl, List.pairwise_append]
    refine ⟨by decide, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact pairwise_coprime ps nd (fun p hp => (atom p hp).2)
    · intro a ha b hb
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
      have high := (atom p hp).1
      rw [Nat.gcd_comm]
      apply atom_coprime (atom p hp).2
      intro div
      have low : 0 < a.1 ∧ a.1 < 17 := by
        simp only [baseMods, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl <;> decide
      have le := Nat.le_of_dvd low.1 div
      omega
  obtain ⟨M, hm, cong⟩ := crtProgression L pos pairs
  refine ⟨M, period L, hm, ?_, ?_⟩
  · intro j
    have r2 := nat_mod_of_dvd_int (cong j (2,1) (by simp [L,baseMods]))
    have r11 := nat_mod_of_dvd_int (cong j (11,0) (by simp [L,baseMods]))
    have r13 := nat_mod_of_dvd_int (cong j (13,2) (by simp [L,baseMods]))
    exact ⟨r2,r11,r13⟩
  · intro j p e c k large hp he pe form hdiv
    have le := Nat.le_of_dvd (positive e he) pe
    have pD : p ∈ ps := List.mem_filter.mpr
      ⟨List.mem_range.mpr (by have := mem_le_sum he; omega), decide_eq_true ⟨large,hp⟩⟩
    have mem : f p ∈ L := List.mem_append_right _ (List.mem_map_of_mem pD)
    have eq : (M+j*period L)%p = chosen p%p := nat_mod_of_dvd_int (cong j (f p) mem)
    have heq := affine_mod_eq (c := c) (k := k) eq
    have dv := Nat.dvd_iff_mod_eq_zero.mpr (heq.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hdiv))
    exact (chosen_spec ⟨large,hp⟩).2 c k form dv

/-- The entire hard family has uniform convergence, with no
assumed existence of a prime-avoiding progression. -/
theorem hard_family_converges {D : List Nat} {g : Nat → Nat}
    {step : Nat → Nat → Nat}
    (two : 2 ∈ D) (three : 3 ∈ D)
    (legal : ∀ e ∈ D, 2 ≤ e)
    (hard : ∀ e ∈ D, e % 2 = 0 → e % 3 = 2)
    (mex : ∀ n a, 0 < n → IMarkReset.IsMex D g n a (step n a))
    (hg : ∀ n, g (n+1) = step (n+1) (g n)) :
    ∃ C : Nat, ∀ (s : Nat) (f : Nat → Nat),
      (∀ n, s ≤ n → f (n+1) = step (n+1) (f n)) →
      ∃ t, s < t ∧ t ≤ s+C ∧ ∀ j, f (t+j) = g (t+j) := by
  obtain ⟨M0,P,h0,small,large⟩ := hard_progression D (fun e he => by
    have := legal e he
    omega)
  refine ⟨7560*P+57, ?_⟩
  intro s f hf
  obtain ⟨t,lo,hi,agree⟩ :=
    prime_progression_converges h0 two three legal hard mex hg hf small large
  exact ⟨t,lo,by omega,agree⟩

#print axioms IMarkNine.hard_family_converges
#print axioms IMarkNine.hard_progression
end IMarkNine
