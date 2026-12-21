import HardProgression
import Stride

namespace IMarkStride
open IMarkCRT

/-- A progression that preserves the protected block modulo all divisors
and places the dilated block in the desired subtraction class. -/
theorem scaled_class_progression_fixed {D : List Nat} {s u base : Nat}
    (hs : 0 < s) (hu : Nat.gcd u s = 1)
    (legal : ∀ e ∈ D, 0 < e) (cop : ∀ e ∈ D, Nat.gcd s e = 1)
    (r : Nat) (hr : r < s) :
    let W := s * period (D.map fun e => (e,0))
    ∃ n₀, n₀ < W ∧
      ∀ j : Nat,
        (∀ e ∈ D, (n₀+j*W)%e = base%e) ∧ (u*(n₀+j*W))%s = r := by
  let L : List (Nat × Int) := D.map fun d => (d, 0)
  let P := period L
  have pp : 0 < P := period_pos (by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    exact legal d hd)
  have pc : Nat.gcd P s = 1 := by
    rw [Nat.gcd_comm]
    exact coprime_period s (by
      intro a ha
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
      exact cop d hd)
  obtain ⟨x,y,hxy⟩ := bezout u s
  rw [hu] at hxy
  let K : List (Nat × Int) := [(P, (base : Int)),(s,x*r)]
  have kp : ∀ a ∈ K, 0 < a.1 := by
    intro a ha
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  have kc : K.Pairwise (fun a b => Nat.gcd a.1 b.1 = 1) := by
    simp [K, List.pairwise_cons, pc]
  obtain ⟨n₀,h₀,progress⟩ := crtProgression K kp kc
  have period_eq : period K = s * P := by simp [K, period, Nat.mul_comm]
  change ∃ n₀, n₀ < s*P ∧ ∀ j : Nat,
    (∀ e ∈ D, (n₀+j*(s*P))%e = base%e) ∧ (u*(n₀+j*(s*P)))%s = r
  rw [← period_eq]
  refine ⟨n₀,h₀,?_⟩
  intro j
  let n := n₀+j*period K
  have hP : (P : Int) ∣ (n : Int) - base := progress j (P,base) (by simp [K])
  have hS : (s : Int) ∣ (n : Int) - x*r := progress j (s,x*r) (by simp [K])
  constructor
  · intro e he
    have eP : e ∣ P := dvd_period (a := (e,0)) (List.mem_map_of_mem he)
    have ePi : (e : Int) ∣ (P : Int) := by
      obtain ⟨k,h⟩ := eP
      exact ⟨(k : Int), by rw [h, Int.ofNat_mul]⟩
    exact IMarkNine.nat_mod_of_dvd_int (Int.dvd_trans ePi hP)
  · have h1 : (s : Int) ∣ (u : Int)*((n : Int)-x*r) := Int.dvd_trans hS (Int.dvd_mul_left _ _)
    have h2 : (s : Int) ∣ -((r : Int)*y) * (s : Int) := Int.dvd_mul_left _ _
    have h3 : (u : Int)*((n : Int)-x*r) + -((r : Int)*y)*(s : Int) =
        ((u*n : Nat) : Int) - r := by
      rw [Int.ofNat_mul, Int.mul_sub, Int.neg_mul]
      have eq : (u : Int)*(x*r) + ((r : Int)*y)*s = r := by
        calc
          _ = (r : Int)*(x*u+y*s) := by rw [Int.mul_add]; congr 1 <;> ac_rfl
          _ = r := by rw [hxy]; simp
      omega
    have hh := Int.dvd_add h1 h2
    rw [h3] at hh
    exact (IMarkNine.nat_mod_of_dvd_int hh).trans (Nat.mod_eq_of_lt hr)

/-- Find a member of a canonical progression just above a given threshold. -/
theorem bounded_progression {a W : Nat} (ha : a < W) (T : Nat) :
    ∃ j : Nat, T < a+j*W ∧ a+j*W ≤ T+2*W := by
  refine ⟨T/W+1, ?_⟩
  have hW : 0 < W := by omega
  have h1 := Nat.mod_add_div T W
  have h2 := Nat.mod_lt T hW
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (T/W) W]
  omega

#print axioms IMarkStride.scaled_class_progression_fixed
#print axioms IMarkStride.bounded_progression
end IMarkStride
