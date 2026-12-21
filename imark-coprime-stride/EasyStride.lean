import Residues
import EasyProgression
open IMarkReset IMarkCRT

namespace IMarkStride

theorem scaled_dvd {e s a n c k : Nat}
    (h : n%e = (s*a)%e) (g : Nat.gcd s e = 1) :
    e ∣ c*n+k*s ↔ e ∣ c*a+k := by
  have m := IMarkNine.affine_mod_eq (c := c) (k := k*s) h
  have fac : c*(s*a)+k*s = s*(c*a+k) := by
    rw [Nat.mul_add, Nat.mul_comm k s]; congr 1; ac_rfl
  rw [fac] at m
  have bridge : (e ∣ c*n+k*s) ↔ e ∣ s*(c*a+k) := by
    simp only [Nat.dvd_iff_mod_eq_zero, m]
  have cancel := @Nat.dvd_gcd_mul_iff_dvd_mul e s (c*a+k)
  rw [Nat.gcd_comm, g, Nat.one_mul] at cancel
  exact bridge.trans cancel.symm

/-- A zero division follower followed by a subtraction-only position
forces the same answer from every preceding guess. -/
theorem force_stride {D : List Nat} {s d b : Nat}
    {g : Nat → Nat} {step : Nat → Nat → Nat}
    (hs : 0 < s) (hb : 0 < b) (hd : 0 < d) (hD : d ∈ D)
    (zero : ZeroLaw D g step) (gz : g b = 0)
    (bott : Bottleneck D (d*b+s)) :
    ∀ a, step (d*b+s) (step (d*b) a) = 0 := by
  intro a
  have nz : step (d*b) a ≠ 0 := by
    intro bad
    have child : (d*b)/d = b := by rw [Nat.mul_comm d b, Nat.mul_div_cancel _ hd]
    exact ((zero _ _ (Nat.mul_pos hd hb)).mp bad).2
      ⟨d,hD,Nat.dvd_mul_right _ _,by rw [child,gz]⟩
  exact (zero _ _ (by omega)).mpr ⟨nz,noDivisionZero bott⟩

theorem easy_stride {D : List Nat} {s d : Nat}
    {g : Nat → Nat} {step : Nat → Nat → Nat}
    (hs : 0 < s) (hD : d ∈ D) (legal : ∀ e ∈ D, 2 ≤ e)
    (cop : ∀ e ∈ D, Nat.gcd s e = 1)
    (two : 2 ∈ D → d%2=0) (three : 3 ∈ D → d%3≠2)
    (zero : ZeroLaw D g step)
    (hg : ∀ n, s ≤ n → g n = step n (g (n-s))) :
    ∃ C, ∀ N (f : Nat → Nat),
        (∀ n, N < n → s ≤ n → f n = step n (f (n-s))) →
        ∀ n, N+C ≤ n → f n = g n := by
  obtain ⟨a,_,_,_,good⟩ := IMarkEasy.easy_residue D d legal two three
  have hd : 0 < d := by have := legal d hD; omega
  have hds : Nat.gcd d s = 1 := by rw [Nat.gcd_comm]; exact cop d hD
  have pos : ∀ e ∈ D, 0 < e := fun e he => by have := legal e he; omega
  /- The modulus output by the CRT construction is independent of r;
     expose it explicitly by specializing the construction's witness. -/
  let K : List (Nat × Int) := D.map fun e => (e,0)
  let W := s * period K
  have hclass := scaled_class_progression_fixed (D := D) (s := s) (u := d)
     (base := s*a) hs hds pos cop
  refine ⟨d*(2*s+2*W+s)+s, ?_⟩
  intro N f hf
  apply agree_on_tail hs hg hf
  intro r hr
  obtain ⟨n₀,h₀,prog⟩ := hclass r hr
  change n₀ < W at h₀
  obtain ⟨j,hlo,hhi⟩ := bounded_progression h₀ (N/d+2*s)
  let b := n₀+j*W
  change N/d+2*s < b at hlo
  change b ≤ N/d+2*s+2*W at hhi
  have bp : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
  have hmod : (d*b)%s = r := (prog j).2
  have hgood (e : Nat) (he : e ∈ D) := (prog j).1 e he
  have b1 : Bottleneck D (b+s) := by
    intro e he h
    have h' : e ∣ 1*b+1*s := by simpa using h
    exact (good e he).1 (by simpa using (scaled_dvd (hgood e he) (cop e he)).mp h')
  have b2 : Bottleneck D (d*b+s) := by
    intro e he h
    have h' : e ∣ d*b+1*s := by simpa using h
    exact (good e he).2.1 (by simpa using (scaled_dvd (hgood e he) (cop e he)).mp h')
  have b3 : Bottleneck D (d*(b+s)+s) := by
    intro e he h
    have h' : e ∣ d*b+(d+1)*s := by simpa [Nat.mul_add, Nat.add_mul, Nat.add_assoc] using h
    exact (good e he).2.2 (by
      simpa [Nat.mul_add, Nat.add_assoc] using (scaled_dvd (hgood e he) (cop e he)).mp h')
  have lo (x : Nat) (hx : b ≤ x) : N+2*s ≤ d*x+s := by
    have z : N/d + 2*s+1 ≤ x := by omega
    have zm := Nat.mul_le_mul_left d z
    have zm' : d*(2*s+1) ≥ 2*s+1 := by
      simpa using Nat.mul_le_mul_right (2*s+1) (show 1 ≤ d by omega)
    have hrem := Nat.mod_lt N hd
    have hdiv := Nat.mod_add_div N d
    have dpos : d ≤ d*(s+1) := by
      simpa using Nat.mul_le_mul_left d (show 1 ≤ s+1 by omega)
    have ss : s ≤ d*s := by simpa using Nat.mul_le_mul_right s (show 1 ≤ d by omega)
    rw [show 2*s+1 = s+(s+1) by omega, Nat.mul_add] at zm'
    rw [show N/d+2*s+1 = N/d+(2*s+1) by omega, Nat.mul_add,
      show 2*s+1 = s+(s+1) by omega, Nat.mul_add] at zm
    omega
  have hi (x : Nat) (hx : x ≤ b+s) :
      d*x+s ≤ N+(d*(2*s+2*W+s)+s) := by
    have z : x ≤ N/d+(2*s+2*W+s) := by omega
    have zm := Nat.mul_le_mul_left d z
    rw [Nat.mul_add] at zm
    have hdiv := Nat.mod_add_div N d
    omega
  have rightmod : (d*(b+s)+s)%s = r := by simp [Nat.mul_add, Nat.add_assoc, Nat.add_mod, hmod, Nat.mod_eq_of_lt hr]
  have leftmod : (d*b+s)%s = r := by simp [Nat.add_mod, hmod, Nat.mod_eq_of_lt hr]
  by_cases gb : g b = 0
  · exact ⟨d*b+s,lo b (by omega),hi b (by omega),leftmod,
      fun a => by simpa using force_stride hs bp hd hD zero gb b2 a⟩
  · have hzero : g (b+s) = 0 := by
      rw [hg (b+s) (by omega), show b+s-s = b by omega]
      exact (zero _ _ (by omega)).mpr ⟨gb,noDivisionZero b1⟩
    exact ⟨d*(b+s)+s,lo (b+s) (by omega),hi (b+s) (by omega),rightmod,
      fun a => by simpa using force_stride hs (Nat.add_pos_left bp s) hd hD zero hzero b3 a⟩

#print axioms IMarkStride.easy_stride
end IMarkStride
