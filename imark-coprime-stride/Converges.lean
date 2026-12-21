import HardStride
open IMarkReset IMarkNine IMarkCRT

namespace IMarkStride

theorem gcd_prod_one {s a b : Nat} (ha : Nat.gcd s a = 1)
    (hb : Nat.gcd s b = 1) : Nat.gcd s (a*b) = 1 := by
  have h := Nat.gcd_mul_dvd_mul_gcd s a b
  simpa [ha,hb] using h

theorem hard_stride {D : List Nat} {s : Nat}
    {g : Nat → Nat} {step : Nat → Nat → Nat}
    (hs : 0 < s) (two : 2 ∈ D) (three : 3 ∈ D)
    (legal : ∀ e ∈ D, 2 ≤ e) (cop : ∀ e ∈ D, Nat.gcd s e = 1)
    (hard : ∀ e ∈ D, e%2=0 → e%3=2)
    (zero : ZeroLaw D g step) (hg : ∀ n, s ≤ n → g n = step n (g (n-s))) :
    ∃ C, ∀ N (f : Nat → Nat),
        (∀ n, N < n → s ≤ n → f n = step n (f (n-s))) →
        ∀ n, N+C ≤ n → f n = g n := by
  have pos : ∀ e ∈ D, 0 < e := fun e he => by have := legal e he; omega
  obtain ⟨M,_,_,small,large⟩ := hard_progression D pos
  have s₂ : s%2 = 1 := by
    by_cases hh : s%2 = 0
    · have dv := Nat.dvd_iff_mod_eq_zero.mpr hh
      have gr := Nat.gcd_eq_right dv
      have cp := cop 2 two
      omega
    · omega
  have s₃ : s%3 ≠ 0 := by
    intro hz
    have gr := Nat.gcd_eq_right (Nat.dvd_iff_mod_eq_zero.mpr hz)
    have cp := cop 3 three
    omega
  have cp : Nat.gcd 72 s = 1 := by
    rw [Nat.gcd_comm]
    exact gcd_prod_one (gcd_prod_one (gcd_prod_one (cop 2 two) (cop 2 two)) (cop 2 two))
      (gcd_prod_one (cop 3 three) (cop 3 three))
  let W := s * period (D.map fun e => (e,0))
  obtain ⟨h2,h11,h13⟩ := small 0
  simp only [Nat.zero_mul, Nat.add_zero] at h2 h11 h13
  have ref (c k e : Nat) (he : e ∈ D) (form : (105*c,k) ∈ forcingForms)
      (dv : e ∣ c*(105*M)+k) : e=2 ∨ e=3 := by
    have eq : c*(105*M) = (105*c)*M := by ac_rfl
    rw [eq] at dv
    apply forbid_extra legal hard form h2 h11 h13 _ he dv
    intro p hp ha pe
    simpa using large 0 p e (105*c) k hp ha he pe form
  refine ⟨72*(2*s+2*W)+229*s, ?_⟩
  intro N f hf
  apply agree_on_tail hs hg hf
  intro r hr
  obtain ⟨n₀,h₀,prog⟩ := scaled_class_progression_fixed (D := D)
    (s := s) (u := 72) (base := s*(105*M)) hs cp pos cop r hr
  change n₀ < W at h₀
  obtain ⟨j,hlo,hhi⟩ := bounded_progression h₀ (N/72+2*s)
  let A := n₀+j*W
  change N/72+2*s < A at hlo
  change A ≤ N/72+2*s+2*W at hhi
  have amod : (72*A)%s = r := (prog j).2
  have guard (c k : Nat) (form : (105*c,k) ∈ forcingForms) :
      Protected D (c*A+k*s) := by
    intro e he hd
    exact ref c k e he form ((scaled_dvd ((prog j).1 e he) (cop e he)).mp hd)
  obtain ⟨t,ht,gz⟩ := hard_stride_candidate A hs s₂ s₃ two three zero hg (by
    intro c k mem
    apply guard
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with h|h|h|h|h|h|h|h <;>
      obtain ⟨rfl,rfl⟩ := h <;> decide)
  have resetform : (105*72,2*t+1) ∈ forcingForms := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have tbound : t ≤ 114 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    omega
  let b := 36*A+t*s
  let n := 2*b+s
  have ne : n = 72*A+(2*t+1)*s := by
    dsimp [n,b]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc 2 36 A, ← Nat.mul_assoc 2 t s, Nat.add_assoc]
  have hmod : n%s = r := by
    rw [ne, Nat.add_mod, Nat.mul_mod_left]
    simpa [amod] using Nat.mod_eq_of_lt hr
  have bot : Bottleneck D n := by
    intro e he dv
    rw [ne] at dv
    have old := (scaled_dvd ((prog j).1 e he) (cop e he)).mp dv
    rcases ref 72 (2*t+1) e he resetform old with rfl | rfl
    · rw [Nat.dvd_iff_mod_eq_zero] at old
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rw [Nat.dvd_iff_mod_eq_zero] at old
      omega
  have al : 0 < A := Nat.lt_of_le_of_lt (Nat.zero_le _) hlo
  have blo : 0 < b := Nat.add_pos_left (Nat.mul_pos (by decide) al) _
  have lower : N+2*s ≤ n := by
    have eu := Nat.mod_add_div N 72
    have rem := Nat.mod_lt N (by decide : 0 < 72)
    have tmp : 0 ≤ (2*t+1)*s := Nat.zero_le _
    rw [ne]
    omega
  have upper : n ≤ N+(72*(2*s+2*W)+229*s) := by
    have eu := Nat.mod_add_div N 72
    have tm := Nat.mul_le_mul_right s (show 2*t+1 ≤ 229 by omega)
    rw [ne]
    omega
  exact ⟨n,lower,upper,hmod,fun a => by
    change step (2*b+s) (step (2*b+s-s) a) = 0
    rw [show 2*b+s-s = 2*b by omega]
    exact force_stride hs blo (by decide) two zero gz bot a⟩

theorem coprime_stride_converges {D : List Nat} {s : Nat}
    {g : Nat → Nat} {step : Nat → Nat → Nat}
    (hs : 0 < s) (nonempty : ∃ e, e ∈ D) (legal : ∀ e ∈ D, 2 ≤ e)
    (cop : ∀ e ∈ D, Nat.gcd s e = 1)
    (mex : ∀ n a, 0 < n → IsMex D g n a (step n a))
    (hg : ∀ n, s ≤ n → g n = step n (g (n-s))) :
    ∃ C, ∀ N (f : Nat → Nat),
        (∀ n, N < n → s ≤ n → f n = step n (f (n-s))) →
        ∀ n, N+C ≤ n → f n = g n := by
  have zero := zeroLaw_of_mex (g := g) mex
  by_cases ease : ∃ d, d ∈ D ∧ (2 ∈ D → d%2=0) ∧ (3 ∈ D → d%3≠2)
  · obtain ⟨d,hd,h2,h3⟩ := ease
    exact easy_stride hs hd legal cop h2 h3 zero hg
  · have two : 2 ∈ D := by
      apply Classical.byContradiction
      intro no
      by_cases yes : 3 ∈ D
      · exact ease ⟨3,yes,fun h => False.elim (no h),fun _ => by decide⟩
      · obtain ⟨d,hd⟩ := nonempty
        exact ease ⟨d,hd,fun h => False.elim (no h),fun h => False.elim (yes h)⟩
    have three : 3 ∈ D := by
      apply Classical.byContradiction
      intro no
      exact ease ⟨2,two,fun _ => by decide,fun h => False.elim (no h)⟩
    have hard (d : Nat) (hd : d ∈ D) (even : d%2=0) : d%3=2 := by
      apply Classical.byContradiction
      intro no
      exact ease ⟨d,hd,fun _ => even,fun _ => no⟩
    exact hard_stride hs two three legal cop hard zero hg

#print axioms IMarkStride.hard_stride
#print axioms IMarkStride.coprime_stride_converges
end IMarkStride
