import HardProgression
import EasyLocal

namespace IMarkEasy
open IMarkNine IMarkCRT

theorem easy_factor {e : Nat} (he : 2 ≤ e) :
    (e = 2 ∨ e = 3 ∨ e = 6 ∨ 4 ∣ e ∨ 9 ∣ e) ∨
      ∃ p, 5 ≤ p ∧ Atom p ∧ p ∣ e := by
  by_cases small : e = 2 ∨ e = 3 ∨ e = 6 ∨ 4 ∣ e ∨ 9 ∣ e
  · exact Or.inl small
  have h4 : e % 4 ≠ 0 := fun h => small (Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_iff_mod_eq_zero.mpr h)))))
  have h9 : e % 9 ≠ 0 := fun h => small (Or.inr (Or.inr (Or.inr (Or.inr (Nat.dvd_iff_mod_eq_zero.mpr h)))))
  have neq : e ≠ 2 ∧ e ≠ 3 ∧ e ≠ 6 :=
    ⟨fun h => small (Or.inl h), fun h => small (Or.inr (Or.inl h)),
      fun h => small (Or.inr (Or.inr (Or.inl h)))⟩
  have fac : ∃ m, 2 ≤ m ∧ m%2 ≠ 0 ∧ m%3 ≠ 0 ∧ m ∣ e := by
    rcases neq with ⟨n2,n3,n6⟩
    by_cases t : e % 2 = 0
    · by_cases h : e % 3 = 0
      · refine ⟨e/6,by omega,by omega,by omega,⟨6,by omega⟩⟩
      · refine ⟨e/2,by omega,by omega,by omega,⟨2,by omega⟩⟩
    · by_cases h : e % 3 = 0
      · refine ⟨e/3,by omega,by omega,by omega,⟨3,by omega⟩⟩
      · exact ⟨e,he,t,h,Nat.dvd_refl e⟩
  obtain ⟨m, hm, h2, h3, me⟩ := fac
  obtain ⟨p, hp, pm⟩ := atom_factor m hm
  have hp2 := hp.1
  have not2 : p ≠ 2 := fun h => h2 (Nat.dvd_iff_mod_eq_zero.mp (h ▸ pm))
  have not3 : p ≠ 3 := fun h => h3 (Nat.dvd_iff_mod_eq_zero.mp (h ▸ pm))
  have not4 : p ≠ 4 := by
    intro h
    have t := hp.2 2 (by rw [h]; decide)
    omega
  exact Or.inr ⟨p,by omega,hp,Nat.dvd_trans pm me⟩

theorem ok_transfer {e d₁ d₂ a b : Nat}
    (hd : d₁%e = d₂%e) (ha : a%e = b%e) (hb : ok e d₂ b) : ok e d₁ a := by
  have eq1 : (a+1)%e = (b+1)%e := by
    calc
      (a+1)%e = (a%e+1%e)%e := Nat.add_mod _ _ _
      _ = (b%e+1%e)%e := by rw [ha]
      _ = (b+1)%e := (Nat.add_mod _ _ _).symm
  have affine (x y : Nat) (hxy : x%e = y%e) : (d₁*x+1)%e = (d₂*y+1)%e := by
    have prod : (d₁*x)%e = (d₂*y)%e := by
      calc
        (d₁*x)%e = (d₁%e*(x%e))%e := Nat.mul_mod _ _ _
        _ = (d₂%e*(y%e))%e := by rw [hd,hxy]
        _ = (d₂*y)%e := (Nat.mul_mod _ _ _).symm
    calc
      (d₁*x+1)%e = ((d₁*x)%e+1%e)%e := Nat.add_mod _ _ _
      _ = ((d₂*y)%e+1%e)%e := by rw [prod]
      _ = (d₂*y+1)%e := (Nat.add_mod _ _ _).symm
  unfold ok at *
  simpa only [Nat.dvd_iff_mod_eq_zero, eq1, affine a b ha, affine (a+1) (b+1) eq1] using hb

theorem ok_factors {p e d a : Nat} (pe : p ∣ e) (h : ok p d a) : ok e d a :=
  ⟨fun h' => h.1 (Nat.dvd_trans pe h'),
   fun h' => h.2.1 (Nat.dvd_trans pe h'),
   fun h' => h.2.2 (Nat.dvd_trans pe h')⟩

theorem prime_residue {p : Nat} (hp : Atom p) (large : 5 ≤ p) (d : Nat) :
    ∃ r, r < p ∧ ok p d r := by
  let fs := [(1,1),(d,1),(d,d+1)]
  have short : fs.length < p := by change 3 < p; omega
  have no1 : ¬ p ∣ 1 := by simp; omega
  obtain ⟨r,hr,h⟩ := avoiding_forms hp fs short (by
    intro c k hc
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h|h|h <;> rcases h with ⟨rfl,rfl⟩
    · exact Or.inr no1
    · exact Or.inr no1
    · by_cases hd : p ∣ d
      · exact Or.inr (fun ht => no1 ((Nat.dvd_add_iff_right hd).mpr ht))
      · exact Or.inl hd)
  refine ⟨r,hr,?_, ?_, ?_⟩
  · simpa only [Nat.one_mul] using h 1 1 (by simp [fs])
  · exact h d 1 (by simp [fs])
  · intro hd
    exact h d (d+1) (by simp [fs]) (by
      simpa [Nat.mul_add, Nat.add_assoc] using hd)

private noncomputable def chosen (d p : Nat) : Nat := by
  classical
  exact if h : 5 ≤ p ∧ Atom p then Classical.choose (prime_residue h.2 h.1 d) else 0

private theorem chosen_ok {d p : Nat} (h : 5 ≤ p ∧ Atom p) : ok p d (chosen d p) := by
  rw [chosen,dif_pos h]
  exact (Classical.choose_spec (prime_residue h.2 h.1 d)).2

theorem easy_residue (D : List Nat) (d : Nat) (legal : ∀ e ∈ D, 2 ≤ e)
    (two : 2 ∈ D → d%2=0) (three : 3 ∈ D → d%3≠2) :
    ∃ a P, a < P ∧ (∀ e ∈ D, e ∣ P) ∧ ∀ e ∈ D, ok e d a := by
  classical
  obtain ⟨b, hb, h4, h9, h6, h2, h3⟩ := local36 (d%36) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  let ps := (List.range (D.sum+1)).filter (fun p => decide (5 ≤ p ∧ Atom p))
  let f (p : Nat) : Nat × Int := (p, chosen d p)
  let L := (36,(b : Int)) :: ps.map f
  have atom (p : Nat) (h : p ∈ ps) : 5 ≤ p ∧ Atom p :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have nd : ps.Nodup := List.Pairwise.filter _ List.nodup_range
  have pos : ∀ a ∈ L, 0 < a.1 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ht
    · change 0 < 36; decide
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact Nat.lt_of_lt_of_le (by decide) (atom p hp).1
  have pairs : L.Pairwise (fun a b => Nat.gcd a.1 b.1=1) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      have ⟨high,pAtom⟩ := atom p hp
      rw [Nat.gcd_comm]
      apply atom_coprime pAtom
      intro hd
      have n2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
      have n3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
      exact n3 (atom_cancel pAtom n3 (atom_cancel pAtom n2 (atom_cancel pAtom n2
        (show p ∣ 2*(2*(3*3)) from hd))))
    · rw [List.pairwise_map]
      exact pairwise_coprime ps nd (fun p hp => (atom p hp).2)
  obtain ⟨a, ha, crt⟩ := crtProgression L pos pairs
  have a36 : a%36 = b%36 := by
    have raw := crt 0 (36,(b : Int)) (by simp [L])
    have simplified : (36 : Int) ∣ (a : Int)-(b : Int) := by simpa using raw
    exact nat_mod_of_dvd_int simplified
  have forSmall {e : Nat} (h : e ∣ 36) (okb : ok e (d%36) b) : ok e d a := by
    apply ok_transfer (d₂ := d%36) (b := b) (Nat.mod_mod_of_dvd d h).symm _ okb
    have eq := congrArg (fun n : Nat => n%e) a36
    simpa only [Nat.mod_mod_of_dvd _ h] using eq
  have product_pos : 0 < natProduct D := by
    have aux : ∀ W : List Nat, (∀ e ∈ W, 2 ≤ e) → 0 < natProduct W := by
      intro W
      induction W with
      | nil => decide
      | cons x xs ih =>
        intro low
        exact Nat.mul_pos (by have := low x (by simp); omega)
          (ih (fun e he => low e (by simp [he])))
    exact aux D legal
  have product_mem (e : Nat) (he : e ∈ D) : e ∣ natProduct D := by
    have aux (W : List Nat) (h : e ∈ W) : e ∣ natProduct W := by
      induction W with
      | nil => simp at h
      | cons x xs ih =>
        rcases List.mem_cons.mp h with rfl | h'
        · exact Nat.dvd_mul_right _ _
        · exact Nat.dvd_mul_left_of_dvd (ih h') _
    exact aux D he
  let P := period L * natProduct D
  have hperiod : period L ≤ P := by
    have h := Nat.mul_le_mul_left (period L) (show 1 ≤ natProduct D by omega)
    simpa [P] using h
  refine ⟨a,P,by omega,fun e he => Nat.dvd_mul_left_of_dvd (product_mem e he) _,?_⟩
  intro e he
  rcases easy_factor (legal e he) with small | ⟨p,high,hp,pe⟩
  · rcases small with rfl | rfl | rfl | d4 | d9
    · apply forSmall (by decide)
      exact h2 (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 36)] using two he)
    · apply forSmall (by decide)
      exact h3 (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 36)] using three he)
    · exact forSmall (by decide) h6
    · exact ok_factors d4 (forSmall (by decide) h4)
    · exact ok_factors d9 (forSmall (by decide) h9)
  · have le := Nat.le_of_dvd (by have := legal e he; omega) pe
    have pD : p ∈ ps := List.mem_filter.mpr
      ⟨List.mem_range.mpr (by have := mem_le_sum he; omega),decide_eq_true ⟨high,hp⟩⟩
    have mem : f p ∈ L := List.mem_cons_of_mem _ (List.mem_map_of_mem pD)
    have raw := crt 0 (f p) mem
    have simplified : (p : Int) ∣ (a : Int)-(chosen d p : Int) := by simpa [f] using raw
    have eq := nat_mod_of_dvd_int simplified
    exact ok_factors pe (ok_transfer rfl eq (chosen_ok ⟨high,hp⟩))

#print axioms IMarkEasy.easy_residue
end IMarkEasy
