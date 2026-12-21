import Init

namespace IMarkNine

def Atom (p : Nat) : Prop := 2 ≤ p ∧ ∀ q, q ∣ p → q = 1 ∨ q = p

theorem atom_factor (n : Nat) (hn : 2 ≤ n) : ∃ p, Atom p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Atom n
    · exact ⟨n, h, Nat.dvd_refl n⟩
    · have bad : ∃ q, q ∣ n ∧ q ≠ 1 ∧ q ≠ n := by
        apply Classical.byContradiction
        intro no
        exact h ⟨hn, by
          intro q qn
          by_cases e : q = 1
          · exact Or.inl e
          · by_cases same : q = n
            · exact Or.inr same
            · exact False.elim (no ⟨q, qn, e, same⟩)⟩
      obtain ⟨q, qn, hq1, hqn⟩ := bad
      have hle := Nat.le_of_dvd (by omega : 0 < n) qn
      have hpos : 0 < q := by
        by_cases hz : q = 0
        · simp [hz] at qn
          omega
        · omega
      obtain ⟨p,hp,hpq⟩ := ih q (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpq qn⟩

theorem atom_range {p : Nat} (hp : Atom p) (hlt : p < 17) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  have hmod (q : Nat) (hq : 1 < q) (hqp : q < p) : p % q ≠ 0 := by
    intro hd
    have hh := hp.2 q (Nat.dvd_iff_mod_eq_zero.mpr hd)
    omega
  have h₂ := hp.1
  by_cases at2 : p ≤ 2
  · omega
  · have h2 := hmod 2 (by decide) (by omega)
    by_cases at3 : p ≤ 3
    · omega
    · have h3 := hmod 3 (by decide) (by omega)
      omega

/-- An allowed even divisor in the hard case has residue 2 modulo 3.
Every extra divisor contains a fixed forbidden factor or a large atom. -/
theorem guard_factor {e : Nat} (he : 2 ≤ e) (h2 : e ≠ 2) (h3 : e ≠ 3)
    (hard : e % 2 = 0 → e % 3 = 2) :
    (5 ∣ e ∨ 7 ∣ e ∨ 8 ∣ e ∨ 9 ∣ e ∨ 11 ∣ e ∨ 13 ∣ e) ∨
    ∃ p, 17 ≤ p ∧ Atom p ∧ p ∣ e := by
  by_cases h8 : 8 ∣ e
  · exact Or.inl (Or.inr (Or.inr (Or.inl h8)))
  by_cases h9 : 9 ∣ e
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h9))))
  have factor : ∃ m, 2 ≤ m ∧ m % 2 ≠ 0 ∧ m % 3 ≠ 0 ∧ m ∣ e := by
    have h8m := mt Nat.dvd_iff_mod_eq_zero.mpr h8
    have h9m := mt Nat.dvd_iff_mod_eq_zero.mpr h9
    by_cases ho : e % 2 = 0
    · have ht := hard ho
      by_cases h4 : e % 4 = 0
      · refine ⟨e/4, by omega, by omega, by omega, ?_⟩
        refine ⟨4, by omega⟩
      · refine ⟨e/2, by omega, by omega, by omega, ?_⟩
        refine ⟨2, by omega⟩
    · by_cases ht : e % 3 = 0
      · refine ⟨e/3, by omega, by omega, by omega, ?_⟩
        exact ⟨3, by omega⟩
      · exact ⟨e, he, ho, ht, Nat.dvd_refl e⟩
  obtain ⟨m, hm, mo, mt, me⟩ := factor
  obtain ⟨p, hp, pm⟩ := atom_factor m hm
  have pe := Nat.dvd_trans pm me
  by_cases h : p < 17
  · rcases atom_range hp h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (mo (Nat.dvd_iff_mod_eq_zero.mp pm))
    · exact False.elim (mt (Nat.dvd_iff_mod_eq_zero.mp pm))
    · exact Or.inl (Or.inl pe)
    · exact Or.inl (Or.inr (Or.inl pe))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl pe)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr pe)))))
  · exact Or.inr ⟨p, by omega, hp, pe⟩

end IMarkNine
