import ArithmeticGuards

namespace IMarkNine

theorem atom_coprime {p n : Nat} (hp : Atom p) (nd : ¬ p ∣ n) :
    Nat.gcd p n = 1 := by
  rcases hp.2 (Nat.gcd p n) (Nat.gcd_dvd_left p n) with h | h
  · exact h
  · exact False.elim (nd (h ▸ Nat.gcd_dvd_right p n))

theorem atom_cancel {p c t : Nat} (hp : Atom p) (nd : ¬ p ∣ c)
    (h : p ∣ c*t) : p ∣ t := by
  have h' := (Nat.dvd_gcd_mul_iff_dvd_mul (k := p) (n := c) (m := t)).mpr h
  simpa [atom_coprime hp nd] using h'

def natProduct : List Nat → Nat
  | [] => 1
  | x :: xs => x * natProduct xs

theorem atom_avoid_product (p : Nat) (hp : Atom p) (large : 17 ≤ p)
    (xs : List Nat) (small : ∀ x ∈ xs, 0 < x ∧ x < 17) :
    ¬ p ∣ natProduct xs := by
  induction xs with
  | nil =>
    simp only [natProduct, Nat.dvd_one]
    omega
  | cons x xs ih =>
    intro hd
    have hx := small x (by simp)
    have no : ¬ p ∣ x := by
      intro div
      have le := Nat.le_of_dvd hx.1 div
      omega
    have hd' : p ∣ x*natProduct xs := hd
    exact ih (fun y hy => small y (by simp [hy])) (atom_cancel hp no hd')

theorem no_coefficient {p c k : Nat} (hp : Atom p) (large : 17 ≤ p)
    (form : (c,k) ∈ forcingForms) : ¬ p ∣ c := by
  have hc : c ∣ 7560 := by
    simp only [forcingForms, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at form
    rcases form with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      obtain ⟨rfl,rfl⟩ := h <;> decide
  intro hd
  have avoid := atom_avoid_product p hp large [2,2,2,3,3,3,5,7]
    (by intro x hx; simp at hx; omega)
  exact avoid (Nat.dvd_trans hd hc)

theorem unique_root {p c k u v : Nat} (hp : Atom p) (cn : ¬ p ∣ c)
    (hu : u < p) (hv : v < p) (du : p ∣ c*u+k) (dv : p ∣ c*v+k) : u = v := by
  have one (x y : Nat) (hx : x < p) (hxy : y ≤ x)
      (dx : p ∣ c*x+k) (dy : p ∣ c*y+k) : x = y := by
    have h := Nat.dvd_sub dx dy
    have sub : c*(x-y) = (c*x+k)-(c*y+k) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [← sub] at h
    have h' := atom_cancel hp cn h
    have hz : x-y=0 := by
      have lt : x-y < p := by omega
      simpa only [Nat.mod_eq_of_lt lt] using Nat.dvd_iff_mod_eq_zero.mp h'
    omega
  by_cases h : v ≤ u
  · exact one u v hu h du dv
  · exact (one v u hv (by omega) dv du).symm

theorem inclusion_length {xs ys : List Nat} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have nd' := List.nodup_cons.mp nd
    have hx := sub x (by simp)
    have sub' (y : Nat) (hy : y ∈ xs) : y ∈ ys.erase x := by
      have hne : y ≠ x := by
        intro h
        exact nd'.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).2 (sub y (by simp [hy]))
    have hle := ih nd'.2 sub'
    have he := List.length_erase_of_mem hx
    simp only [List.length_cons]
    have nz : 0 < ys.length := by cases ys <;> simp_all
    omega

private noncomputable def forbidden (p : Nat) (F : Nat × Nat) : Nat := by
  classical
  exact if h : ∃ r, r < p ∧ p ∣ F.1*r+F.2 then Classical.choose h else 0

/-- Each admissible affine form excludes at most one root modulo p. -/
theorem avoiding_forms {p : Nat} (hp : Atom p) (forms : List (Nat × Nat))
    (shorter : forms.length < p)
    (admissible : ∀ c k, (c,k) ∈ forms → ¬ p ∣ c ∨ ¬ p ∣ k) :
    ∃ r, r < p ∧ ∀ c k, (c,k) ∈ forms → ¬ p ∣ c*r+k := by
  classical
  let roots := forms.map (forbidden p)
  have short : roots.length = forms.length := by simp [roots]
  have existsGood : ∃ r ∈ List.range p, r ∉ roots := by
    apply Classical.byContradiction
    intro no
    have inc (r : Nat) (hr : r ∈ List.range p) : r ∈ roots := by
      apply Classical.byContradiction
      intro h
      exact no ⟨r,hr,h⟩
    have contra := inclusion_length List.nodup_range inc
    rw [List.length_range, short] at contra
    omega
  obtain ⟨r,hr,hnr⟩ := existsGood
  have less : r < p := List.mem_range.mp hr
  refine ⟨r,less,?_⟩
  intro c k form div
  let h : ∃ z, z < p ∧ p ∣ (c,k).1*z+(c,k).2 := ⟨r,less,div⟩
  have hh := Classical.choose_spec h
  have cop : ¬ p ∣ c := by
    intro pc
    rcases admissible c k form with hc | hk
    · exact hc pc
    · exact hk ((Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd pc r)).mpr div)
  have qeq : r = forbidden p (c,k) := by
    rw [forbidden, dif_pos h]
    exact unique_root hp cop less hh.1 div hh.2
  apply hnr
  rw [qeq]
  exact List.mem_map.mpr ⟨(c,k),form,rfl⟩

theorem large_avoiding_residue {p : Nat} (hp : Atom p) (large : 17 ≤ p) :
    ∃ r, r < p ∧ ∀ c k, (c,k) ∈ forcingForms → ¬ p ∣ c*r+k := by
  apply avoiding_forms hp forcingForms
  · have size : forcingForms.length = 16 := rfl
    omega
  · intro c k h
    exact Or.inl (no_coefficient hp large h)

#print axioms IMarkNine.large_avoiding_residue

end IMarkNine
