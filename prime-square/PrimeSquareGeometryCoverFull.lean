import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.Ring

open Polynomial UniqueFactorizationMonoid

namespace PrimeSquareMathlib

theorem alignedCounts (p a b : Int) (hp : 0 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = p)
    (ho : p % 2 = 1) (hdiv : p ∣ b-a) : a = 0 ∨ b = 0 := by
  obtain ⟨k, hk⟩ := hdiv
  have hu : k ≤ 1 := by
    by_cases h : k ≤ 1
    · exact h
    · have h0 : 0 ≤ k - 2 := by omega
      have hm := Int.mul_nonneg (show 0 ≤ p by omega) h0
      rw [Int.mul_sub, show p * 2 = p + p by omega] at hm
      omega
  have hl : -1 ≤ k := by
    by_cases h : -1 ≤ k
    · exact h
    · have h0 : 0 ≤ -2 - k := by omega
      have hm := Int.mul_nonneg (show 0 ≤ p by omega) h0
      rw [Int.mul_sub, show p * (-2) = -p - p by omega] at hm
      omega
  have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hcases with h | h | h
  · rw [h, show p * (-1) = -p by omega] at hk
    exact Or.inr (by omega)
  · rw [h, Int.mul_zero] at hk
    omega
  · rw [h, Int.mul_one] at hk
    exact Or.inl (by omega)

/-- Projection algebra dichotomy in a UFD. The board is the product of two primes.
If the tile profile lacks either board prime factor, all placements belong to one class. -/
theorem factorOrAlignment {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (F H Ux Uy Vx Vy P Q : R) (ev : R →+* ℤ)
    (p a b : ℤ) (hp : 0 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=p) (ho : p % 2=1)
    (hP : Prime P) (hQ : Prime Q)
    (hx : F*Ux + H*Vx = P*Q) (hy : H*Uy + F*Vy = P*Q)
    (hF : ev F = p) (hV : ev Vx = b) (hU : ev Uy = a) :
    (a=0 ∨ b=0) ∨ (P ∣ F ∨ Q ∣ F) := by
  classical
  by_cases hfac : P ∣ F ∨ Q ∣ F
  · exact Or.inr hfac
  apply Or.inl
  have hF0 : F ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hF
    omega
  have hno : ∀ ⦃d : R⦄, d ∣ F → d ∣ H → ¬ Prime d := by
    intro d hdF hdH hdprime
    have hprod : d ∣ P*Q := by
      rw [← hx]
      exact dvd_add (dvd_mul_of_dvd_left hdF _) (dvd_mul_of_dvd_left hdH _)
    rcases hdprime.dvd_mul.mp hprod with hdp | hdq
    · have hassoc := hdprime.associated_of_dvd hP hdp
      exact hfac (Or.inl (dvd_trans hassoc.dvd' hdF))
    · have hassoc := hdprime.associated_of_dvd hQ hdq
      exact hfac (Or.inr (dvd_trans hassoc.dvd' hdF))
  have heq : H*(Vx-Uy) = F*(Vy-Ux) := calc
    H*(Vx-Uy) = (F*Ux+H*Vx) - H*Uy - F*Ux := by ring
    _ = (H*Uy+F*Vy) - H*Uy - F*Ux := by rw [hx,hy]
    _ = F*(Vy-Ux) := by ring
  have hd : F ∣ Vx-Uy := dvd_of_dvd_mul_right_of_no_prime_factors (b := H) hF0 @hno ⟨Vy-Ux,heq⟩
  obtain ⟨z,hz⟩ := hd
  have he := congrArg ev hz
  rw [map_sub, map_mul, hF, hV, hU] at he
  exact alignedCounts p a b hp ha hb hs ho ⟨ev z, he⟩

/-- Actual integer polynomial version, for coordinate projections. -/
theorem coordinateProjection (p : ℕ) (hp : p.Prime)
    (F H Ux Uy Vx Vy : Polynomial ℤ)
    (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=(p:ℤ)) (ho : (p:ℤ)%2=1)
    (hx : F*Ux + H*Vx = C (p:ℤ)*cyclotomic p ℤ)
    (hy : H*Uy + F*Vy = C (p:ℤ)*cyclotomic p ℤ)
    (hF : F.eval 1 = p) (hV : Vx.eval 1 = b) (hU : Uy.eval 1 = a) :
    (a=0 ∨ b=0) ∨ (C (p:ℤ) ∣ F ∨ cyclotomic p ℤ ∣ F) := by
  have hP : Prime (C (p:ℤ)) := prime_C_iff.mpr (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))
  have hQ : Prime (cyclotomic p ℤ) := irreducible_iff_prime.mp (cyclotomic.irreducible hp.pos)
  exact factorOrAlignment F H Ux Uy Vx Vy _ _ (evalRingHom 1) p a b (by exact_mod_cast hp.pos)
    ha hb hs ho hP hQ hx hy hF hV hU

/-- Diagonal projections: the board polynomial is the square of the cyclotomic. -/
theorem diagonalProjection (p : ℕ) (hp : p.Prime)
    (F H Ux Uy Vx Vy : Polynomial ℤ)
    (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=(p:ℤ)) (ho : (p:ℤ)%2=1)
    (hx : F*Ux + H*Vx = cyclotomic p ℤ*cyclotomic p ℤ)
    (hy : H*Uy + F*Vy = cyclotomic p ℤ*cyclotomic p ℤ)
    (hF : F.eval 1 = p) (hV : Vx.eval 1 = b) (hU : Uy.eval 1 = a) :
    (a=0 ∨ b=0) ∨ cyclotomic p ℤ ∣ F := by
  have hQ : Prime (cyclotomic p ℤ) := irreducible_iff_prime.mp (cyclotomic.irreducible hp.pos)
  have h := factorOrAlignment F H Ux Uy Vx Vy _ _ (evalRingHom 1) p a b (by exact_mod_cast hp.pos)
    ha hb hs ho hQ hQ hx hy hF hV hU
  tauto

#print axioms alignedCounts
#print axioms factorOrAlignment
#print axioms coordinateProjection
#print axioms diagonalProjection
end PrimeSquareMathlib

namespace PrimeSquareMathlib
/-- A nonzero profile of mass p and width at most p with a cyclotomic factor
is exactly the uniform profile. -/
theorem cyclotomicDivUniform (p : ℕ) (hp : p.Prime) (F : Polynomial ℤ)
    (hdeg : F.natDegree ≤ p-1) (hmass : F.eval 1 = p)
    (hdiv : cyclotomic p ℤ ∣ F) : F = cyclotomic p ℤ := by
  obtain ⟨G,rfl⟩ := hdiv
  letI : Fact p.Prime := ⟨hp⟩
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hG0 : G ≠ 0 := by
    intro hz
    simp [hz] at hmass
    omega
  rw [natDegree_mul (cyclotomic_ne_zero p ℤ) hG0,
    natDegree_cyclotomic, Nat.totient_prime hp] at hdeg
  have hzero : G.natDegree = 0 := by omega
  have hconst : G = C (G.coeff 0) := eq_C_of_natDegree_eq_zero hzero
  have hm : (p:ℤ) * G.coeff 0 = p := by
    rw [hconst, eval_mul, eval_C, eval_one_cyclotomic_prime] at hmass
    exact hmass
  have hc : G.coeff 0 = 1 := mul_left_cancel₀ hp0 (by simpa using hm)
  rw [hconst,hc,C_1,mul_one]

/-- A nonnegative integer coefficient polynomial of mass one is one monomial. -/
theorem massOneMonomial (G : Polynomial ℤ) (hn : ∀ i, 0 ≤ G.coeff i)
    (hm : G.eval 1 = 1) : ∃ i : ℕ, G = monomial i 1 := by
  classical
  have hsum : ∑ j ∈ G.support, G.coeff j = 1 := by
    rw [eval_eq_sum, Polynomial.sum] at hm
    simpa using hm
  have hG0 : G ≠ 0 := by
    intro h
    simp [h] at hm
  obtain ⟨i,hi⟩ := support_nonempty.mpr hG0
  have hi0 : G.coeff i ≠ 0 := mem_support_iff.mp hi
  have hib : G.coeff i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hn j) hi
  have hi1 : G.coeff i = 1 := by have := hn i; omega
  have hsumErase : ∑ j ∈ G.support.erase i, G.coeff j = 0 := by
    have h := Finset.sum_erase_add G.support G.coeff hi
    omega
  have hothers := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => hn j)).mp hsumErase
  refine ⟨i, ?_⟩
  ext j
  by_cases hj : j=i
  · subst j
    simp [hi1]
  · have hz : G.coeff j = 0 := by
      by_cases hs : j ∈ G.support
      · exact hothers j (Finset.mem_erase.mpr ⟨hj,hs⟩)
      · exact not_not.mp (fun h => hs (mem_support_iff.mpr h))
    simp [coeff_monomial, hj, Ne.symm hj, hz]

/-- If p divides every column count and the positive total is p, all mass is on a single column. -/
theorem constantDivConcentrated (p : ℕ) (hp : 0 < p) (F : Polynomial ℤ)
    (hn : ∀ i, 0 ≤ F.coeff i) (hm : F.eval 1 = p)
    (hd : C (p:ℤ) ∣ F) : ∃ i : ℕ, F = monomial i (p:ℤ) := by
  obtain ⟨G,rfl⟩ := hd
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  have hp0 : (p:ℤ) ≠ 0 := by omega
  have hgn : ∀ i, 0 ≤ G.coeff i := by
    intro i
    have h := hn i
    rw [coeff_C_mul] at h
    exact nonneg_of_mul_nonneg_right h hp'
  have hgm : G.eval 1 = 1 := by
    rw [eval_mul, eval_C] at hm
    exact mul_left_cancel₀ hp0 (by simpa using hm)
  obtain ⟨i,hi⟩ := massOneMonomial G hgn hgm
  refine ⟨i, ?_⟩
  rw [hi,C_mul_monomial,mul_one]

#print axioms cyclotomicDivUniform
#print axioms massOneMonomial
#print axioms constantDivConcentrated
end PrimeSquareMathlib

namespace PrimeSquareMathlib

/-- The coordinate projection dichotomy with both factor branches fully evaluated. -/
theorem coordinateProfileDichotomy (p : ℕ) (hp : p.Prime)
    (F H Ux Uy Vx Vy : Polynomial ℤ)
    (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=(p:ℤ)) (ho : (p:ℤ)%2=1)
    (hx : F*Ux + H*Vx = C (p:ℤ)*cyclotomic p ℤ)
    (hy : H*Uy + F*Vy = C (p:ℤ)*cyclotomic p ℤ)
    (hF : F.eval 1 = p) (hV : Vx.eval 1 = b) (hU : Uy.eval 1 = a)
    (hn : ∀ i, 0 ≤ F.coeff i) (hdeg : F.natDegree ≤ p-1) :
    (a=0 ∨ b=0) ∨ ((∃ i : ℕ, F = monomial i (p:ℤ)) ∨ F = cyclotomic p ℤ) := by
  rcases coordinateProjection p hp F H Ux Uy Vx Vy a b ha hb hs ho hx hy hF hV hU with h | h
  · exact Or.inl h
  · apply Or.inr
    rcases h with h | h
    · exact Or.inl (constantDivConcentrated p hp.pos F hn hF h)
    · exact Or.inr (cyclotomicDivUniform p hp F hdeg hF h)

/-- The diagonal projection dichotomy; span bound follows from cell connectivity. -/
theorem diagonalProfileDichotomy (p : ℕ) (hp : p.Prime)
    (F H Ux Uy Vx Vy : Polynomial ℤ)
    (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=(p:ℤ)) (ho : (p:ℤ)%2=1)
    (hx : F*Ux + H*Vx = cyclotomic p ℤ*cyclotomic p ℤ)
    (hy : H*Uy + F*Vy = cyclotomic p ℤ*cyclotomic p ℤ)
    (hF : F.eval 1 = p) (hV : Vx.eval 1 = b) (hU : Uy.eval 1 = a)
    (hdeg : F.natDegree ≤ p-1) :
    (a=0 ∨ b=0) ∨ F = cyclotomic p ℤ := by
  rcases diagonalProjection p hp F H Ux Uy Vx Vy a b ha hb hs ho hx hy hF hV hU with h | h
  · exact Or.inl h
  · exact Or.inr (cyclotomicDivUniform p hp F hdeg hF h)

#print axioms coordinateProfileDichotomy
#print axioms diagonalProfileDichotomy
end PrimeSquareMathlib

namespace PrimeSquareMathlib
open scoped BigOperators
/-- Placement profile sum: tag false uses F, tag true uses H;
second coordinate is the nonnegative offset of its normalized profile. -/
noncomputable def placementSum (F H : Polynomial ℤ) : List (Bool × ℕ) → Polynomial ℤ
  | [] => 0
  | (sw, k)::ps => (if sw then H else F) * X^k + placementSum F H ps

noncomputable def translationSum (tag : Bool) : List (Bool × ℕ) → Polynomial ℤ
  | [] => 0
  | (sw,k)::ps => (if sw = tag then X^k else 0) + translationSum tag ps

def classCount (tag : Bool) : List (Bool × ℕ) → ℕ
  | [] => 0
  | (sw,_)::ps => (if sw = tag then 1 else 0) + classCount tag ps

theorem placementSumSplit (F H : Polynomial ℤ) (ps : List (Bool × ℕ)) :
    placementSum F H ps = F*translationSum false ps+H*translationSum true ps := by
  induction ps with
  | nil => simp [placementSum,translationSum]
  | cons v ps ih =>
    obtain ⟨sw,k⟩ := v
    cases sw <;> simp [placementSum,translationSum,ih] <;> ring

theorem translationEval (tag : Bool) (ps : List (Bool × ℕ)) :
    (translationSum tag ps).eval 1 = (classCount tag ps : ℤ) := by
  induction ps with
  | nil => simp [translationSum,classCount]
  | cons v ps ih =>
    obtain ⟨sw,k⟩ := v
    by_cases h : sw=tag <;> simp [translationSum,classCount,h,ih]

theorem classCountTotal (ps : List (Bool × ℕ)) :
    classCount false ps + classCount true ps = ps.length := by
  induction ps with
  | nil => rfl
  | cons v ps ih =>
    obtain ⟨sw,k⟩ := v
    cases sw <;> simp [classCount] <;> omega

noncomputable def boardXProfile (p : ℕ) : Polynomial ℤ :=
  ∑ c ∈ (Finset.range p).product (Finset.range p), X^c.1
noncomputable def boardDiagonalProfile (p : ℕ) : Polynomial ℤ :=
  ∑ c ∈ (Finset.range p).product (Finset.range p), X^(c.1+c.2)

theorem boardXProfileCyclotomic (p : ℕ) (hp : p.Prime) :
    boardXProfile p = C (p:ℤ) * cyclotomic p ℤ := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold boardXProfile
  rw [Finset.product_eq_sprod, Finset.sum_product, cyclotomic_prime]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, ← C_eq_natCast]
  rw [Finset.mul_sum]

theorem boardDiagonalProfileCyclotomic (p : ℕ) (hp : p.Prime) :
    boardDiagonalProfile p = cyclotomic p ℤ * cyclotomic p ℤ := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold boardDiagonalProfile
  rw [Finset.product_eq_sprod, Finset.sum_product, cyclotomic_prime, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]

#print axioms placementSumSplit
#print axioms translationEval
#print axioms classCountTotal
#print axioms boardXProfileCyclotomic
#print axioms boardDiagonalProfileCyclotomic
end PrimeSquareMathlib

namespace PrimeSquareMathlib
theorem countZeroNoTag (tag : Bool) (ps : List (Bool × ℕ))
    (hz : classCount tag ps = 0) : ∀ v ∈ ps, v.1 ≠ tag := by
  induction ps with
  | nil => simp
  | cons w ps ih =>
    obtain ⟨sw,k⟩ := w
    have hst : sw ≠ tag := by
      intro h
      simp [classCount,h] at hz
    have ht : classCount tag ps = 0 := by simpa [classCount,hst,hst.symm] using hz
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · rw [h]; exact hst
    · exact ih ht v h

theorem countDependsOnlyOnTag (tag : Bool) (ps qs : List (Bool × ℕ))
    (hs : ps.map Prod.fst = qs.map Prod.fst) :
    classCount tag ps = classCount tag qs := by
  induction ps generalizing qs with
  | nil =>
    cases qs <;> simp [classCount] at hs ⊢
  | cons w ps ih =>
    cases qs with
    | nil => simp at hs
    | cons v qs =>
      obtain ⟨s,i⟩ := w
      obtain ⟨t,j⟩ := v
      simp at hs
      rcases hs with ⟨rfl,h⟩
      simp [classCount,ih qs h]

/-- Checked result directly from lists of normalized projected placements.
The input hypotheses encode the two marginal coverage equations. -/
theorem alignedCoordinatePlacementLists
    (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (F H : Polynomial ℤ) (xs ys : List (Bool × ℕ))
    (hlen : xs.length=p)
    (htags : xs.map Prod.fst = ys.map Prod.fst)
    (hx : placementSum F H xs = boardXProfile p)
    (hy : placementSum H F ys = boardXProfile p)
    (hF : F.eval 1=p) (hn : ∀ i, 0 ≤ F.coeff i) (hdeg : F.natDegree ≤ p-1) :
    (∀ v ∈ xs, v.1=true) ∨ (∀ v ∈ xs,v.1=false) ∨
    ((∃ i : ℕ, F=monomial i (p:ℤ)) ∨ F=cyclotomic p ℤ) := by
  rw [placementSumSplit,boardXProfileCyclotomic p hp] at hx hy
  have hct := classCountTotal xs
  have hS : (classCount false xs:ℤ) + (classCount true xs:ℤ) = p := by exact_mod_cast hct.trans hlen
  have ho : (p:ℤ)%2=1 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two hodd
    omega
  have hU : (translationSum false ys).eval 1 = (classCount false xs : ℤ) := by
    rw [translationEval,countDependsOnlyOnTag false xs ys htags]
  have h := coordinateProfileDichotomy p hp F H
      (translationSum false xs) (translationSum false ys)
      (translationSum true xs) (translationSum true ys)
      (classCount false xs) (classCount true xs)
      (by positivity) (by positivity) hS ho hx hy hF (translationEval true xs) hU hn hdeg
  rcases h with (h|h)|h
  · apply Or.inl
    have hh : classCount false xs=0 := by exact_mod_cast h
    intro v hv
    have hneq := countZeroNoTag false xs hh v hv
    cases htag : v.1 <;> simp_all
  · apply Or.inr; apply Or.inl
    have hh : classCount true xs=0 := by exact_mod_cast h
    intro v hv
    have hneq := countZeroNoTag true xs hh v hv
    cases htag : v.1 <;> simp_all
  · exact Or.inr (Or.inr h)

#print axioms countZeroNoTag
#print axioms countDependsOnlyOnTag
#print axioms alignedCoordinatePlacementLists
end PrimeSquareMathlib

namespace PrimeSquareMathlib
/-- The normalized projection polynomial of a finite tile, for any integer linear coordinate.
Nonnegative projection values are assumed after translating the profile. -/
noncomputable def cellProfile (T : Finset (ℤ × ℤ)) (proj : ℤ × ℤ → ℤ) : Polynomial ℤ :=
  ∑ v ∈ T, X^(proj v).toNat

theorem profileEval (T : Finset (ℤ × ℤ)) (proj : ℤ × ℤ → ℤ) :
    (cellProfile T proj).eval 1 = (T.card : ℤ) := by
  simp [cellProfile,eval_finset_sum]

theorem profileCoeff (T : Finset (ℤ × ℤ)) (proj : ℤ × ℤ → ℤ)
    (hn : ∀ v ∈ T, 0 ≤ proj v) (i : ℕ) :
    (cellProfile T proj).coeff i = ((T.filter (fun v => proj v=(i:ℤ))).card : ℤ) := by
  classical
  unfold cellProfile
  rw [finset_sum_coeff]
  simp only [coeff_X_pow]
  rw [← Finset.sum_boole (fun v => proj v = (i:ℤ)) T]
  apply Finset.sum_congr rfl
  intro v hv
  have h := hn v hv
  have he : i = (proj v).toNat ↔ proj v = (i:ℤ) := by omega
  simp only [he]

theorem cyclotomicCoeffPrime (p : ℕ) (hp : p.Prime) (i : ℕ) :
    (cyclotomic p ℤ).coeff i = if i<p then 1 else 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [cyclotomic_prime,finset_sum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp

/-- The cyclotomic branch certifies that projection levels 0,...,p−1 each contain exactly one cell. -/
theorem profileUniform (p : ℕ) (hp : p.Prime) (T : Finset (ℤ × ℤ))
    (proj : ℤ × ℤ → ℤ) (hn : ∀ v ∈ T, 0 ≤ proj v)
    (heq : cellProfile T proj = cyclotomic p ℤ) :
    (∀ v ∈ T, proj v < (p:ℤ)) ∧
    (∀ k : ℕ, k<p → ∃ v ∈ T, proj v=(k:ℤ)) ∧
    (∀ v ∈ T, ∀ w ∈ T, proj v=proj w → v=w) := by
  classical
  have hcount (k : ℕ) : ((T.filter fun v => proj v = (k:ℤ)).card : ℤ) =
      if k<p then 1 else 0 := by
    rw [← profileCoeff T proj hn, heq, cyclotomicCoeffPrime p hp]
  have hmem (v : ℤ×ℤ) (hv : v ∈ T) :
      v ∈ T.filter (fun w => proj w=((proj v).toNat:ℤ)) :=
    Finset.mem_filter.mpr ⟨hv,(Int.toNat_of_nonneg (hn v hv)).symm⟩
  refine ⟨?_,?_,?_⟩
  · intro v hv
    have hpos : 0 < (T.filter (fun w => proj w=((proj v).toNat:ℤ))).card :=
      Finset.card_pos.mpr ⟨v,hmem v hv⟩
    have hc := hcount (proj v).toNat
    by_cases hk : (proj v).toNat<p
    · omega
    · rw [if_neg hk] at hc
      omega
  · intro k hk
    have hc := hcount k
    rw [if_pos hk] at hc
    have hc' : 0 < (T.filter (fun v => proj v = (k:ℤ))).card := by omega
    exact Finset.filter_nonempty_iff.mp (Finset.card_pos.mp hc')
  · intro v hv w hw h
    have hf := hmem v hv
    have hg : w ∈ T.filter (fun z => proj z=((proj v).toNat:ℤ)) :=
      Finset.mem_filter.mpr ⟨hw,by rw [←h,Int.toNat_of_nonneg (hn v hv)]⟩
    have hc := hcount (proj v).toNat
    have hle : (T.filter (fun z => proj z=((proj v).toNat:ℤ))).card ≤ 1 := by split at hc <;> omega
    exact Finset.card_le_one.mp hle v hf w hg

#print axioms profileEval
#print axioms profileCoeff
#print axioms profileUniform
end PrimeSquareMathlib

 
namespace PrimeSquareGeometry
abbrev Cell := Int × Int
def Adj (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

inductive Reach (T : Cell → Prop) : Cell → Cell → Prop
  | nil (v : Cell) : T v → Reach T v v
  | step {a b c : Cell} : Reach T a b → T c → Adj b c → Reach T a c

def Connected (T : Cell → Prop) : Prop :=
  ∀ a b, T a → T b → Reach T a b

theorem all_y_equal {T : Cell → Prop}
    (inj : ∀ a b, T a → T b → a.1 = b.1 → a=b)
    {a b : Cell} (r : Reach T a b) : a.2 = b.2 := by
  have mem : ∀ a b, Reach T a b → T b := by
    intro a b r
    cases r with
    | nil ha => exact ha
    | step _ hc _ => exact hc
  induction r with
  | nil => rfl
  | @step b c rr hc he ih =>
    apply ih.trans
    rcases he with h | h
    · exact congrArg Prod.snd (inj b c (mem a b rr) hc h.1)
    · exact h.1

theorem uniform_x_bar {T : Cell → Prop}
    (con : Connected T)
    (inj : ∀ a b, T a → T b → a.1 = b.1 → a=b)
    (nonempty : ∃ a, T a) (lo hi : Int)
    (profile : ∀ x : Int, (∃ y : Int, T (x,y)) ↔ lo ≤ x ∧ x < hi) :
    ∃ y0 : Int, ∀ v : Cell, T v ↔ lo ≤ v.1 ∧ v.1 < hi ∧ v.2 = y0 := by
  obtain ⟨a, ha⟩ := nonempty
  refine ⟨a.2, ?_⟩
  rintro ⟨x,y⟩
  constructor
  · intro hv
    obtain ⟨hx1,hx2⟩ := (profile x).mp ⟨y,hv⟩
    exact ⟨hx1,hx2,all_y_equal inj (con (x,y) a hv ha)⟩
  · rintro ⟨hx1,hx2,rfl⟩
    obtain ⟨z,hz⟩ := (profile x).mpr ⟨hx1,hx2⟩
    have eq : z=a.2 := all_y_equal inj (con (x,z) a hz ha)
    simpa only [eq] using hz

#print axioms uniform_x_bar
end PrimeSquareGeometry


namespace PrimeSquareGeometry

theorem x_step_close {a b : Cell} (h : Adj a b) :
    a.1 ≤ b.1 + 1 ∧ b.1 ≤ a.1 + 1 := by
  rcases h with ⟨hx,_⟩ | ⟨_,hx|hx⟩ <;> omega

theorem x_seen_between {T : Cell → Prop} {a b : Cell}
    (r : Reach T a b) (target : Int)
    (h1 : a.1 ≤ target) (h2 : target ≤ b.1) :
    ∃ y, T (target,y) := by
  induction r with
  | nil ha =>
    have eq : a.1 = target := by omega
    exact ⟨a.2, by simpa only [←eq] using ha⟩
  | @step b c rr hc he ih =>
    by_cases hb : target ≤ b.1
    · exact ih hb
    · have hu := (x_step_close he).2
      have eq : c.1 = target := by omega
      exact ⟨c.2, by simpa only [←eq] using hc⟩

end PrimeSquareGeometry
#print axioms PrimeSquareGeometry.x_seen_between


namespace PrimeSquareGeometry

def level (a : Cell) : Int := a.1+a.2
def Forward (a b : Cell) : Prop :=
  (a.1+1=b.1 ∧ a.2=b.2) ∨ (a.1=b.1 ∧ a.2+1=b.2)

theorem mem_end {T : Cell → Prop} {a b : Cell} (r : Reach T a b) : T b := by
  cases r with
  | nil h => exact h
  | step _ h _ => exact h

theorem level_close {a b : Cell} (h : Adj a b) :
    level a ≤ level b+1 ∧ level b ≤ level a+1 := by
  unfold level
  rcases h with ⟨hx,hy|hy⟩ | ⟨hy,hx|hx⟩ <;> omega

theorem adj_forward {a b : Cell} (h : Adj a b) (hlev : level a + 1 = level b) :
    Forward a b := by
  unfold level at hlev
  rcases h with ⟨hx,hy|hy⟩ | ⟨hy,hx|hx⟩
  · exact Or.inr ⟨hx,hy⟩
  · omega
  · exact Or.inl ⟨hx,hy⟩
  · omega

theorem cross_level {T : Cell → Prop} {a b : Cell}
    (r : Reach T a b) (k : Int)
    (h1 : level a ≤ k) (h2 : k+1 ≤ level b) :
    ∃ u v, T u ∧ T v ∧ level u=k ∧ level v=k+1 ∧ Forward u v := by
  induction r with
  | nil => omega
  | @step b c rr hc he ih =>
    by_cases hb : k+1 ≤ level b
    · exact ih hb
    · have hu := (level_close he).2
      have hbk : level b = k := by omega
      have hck : level c = k+1 := by omega
      exact ⟨b,c,mem_end rr,hc,hbk,hck,adj_forward he (by omega)⟩

theorem consecutive_diagonals_forward {T : Cell → Prop} (con : Connected T)
    (inj : ∀ a b, T a → T b → level a=level b → a=b)
    {a b : Cell} (ha : T a) (hb : T b) (h : level a+1=level b) :
    Forward a b := by
  obtain ⟨u,v,hu,hv,huL,hvL,hf⟩ :=
    cross_level (con a b ha hb) (level a) (Int.le_refl _) (by omega)
  have eu := inj u a hu ha huL
  have ev := inj v b hv hb (hvL.trans h)
  simpa only [eu,ev] using hf

end PrimeSquareGeometry
#print axioms PrimeSquareGeometry.consecutive_diagonals_forward


namespace PrimeSquareGeometry
theorem ordered_monotone_path {T : Cell → Prop} (con : Connected T)
    (inj : ∀ a b, T a → T b → level a=level b → a=b)
    (lo hi : Int)
    (profile : ∀ k, (∃ v, T v ∧ level v=k) ↔ lo ≤ k ∧ k < hi) :
    ∃ f : Int → Cell,
      (∀ k, lo ≤ k → k < hi → T (f k) ∧ level (f k)=k) ∧
      (∀ k, lo ≤ k → k+1 < hi → Forward (f k) (f (k+1))) ∧
      (∀ v, T v → f (level v) = v) := by
  classical
  let f : Int → Cell := fun k =>
    if h : lo ≤ k ∧ k < hi then Classical.choose ((profile k).mpr h) else (0,0)
  have ok (k : Int) (ha : lo ≤ k) (hb : k < hi) : T (f k) ∧ level (f k)=k := by
    unfold f
    rw [dif_pos (And.intro ha hb)]
    exact Classical.choose_spec ((profile k).mpr ⟨ha,hb⟩)
  refine ⟨f,ok,?_,?_⟩
  · intro k hk hl
    have h0 := ok k hk (by omega)
    have h1 := ok (k+1) (by omega) hl
    exact consecutive_diagonals_forward con inj h0.1 h1.1 (by rw [h0.2,h1.2])
  · intro v hv
    obtain ⟨h1,h2⟩ := (profile (level v)).mp ⟨v,hv,rfl⟩
    obtain ⟨vv,ll⟩ := ok (level v) h1 h2
    exact inj _ _ vv hv ll
end PrimeSquareGeometry
#print axioms PrimeSquareGeometry.ordered_monotone_path



namespace PrimeSquareMathlib
open PrimeSquareGeometry

theorem profileUniformInterval (p : ℕ) (hp : p.Prime) (T : Finset Cell)
    (proj : Cell → ℤ) (hn : ∀ v ∈ T, 0 ≤ proj v)
    (heq : cellProfile T proj = cyclotomic p ℤ) :
    ∀ k : ℤ, (∃ v ∈ T, proj v=k) ↔ 0 ≤ k ∧ k < (p:ℤ) := by
  obtain ⟨hb,he,hi⟩ := profileUniform p hp T proj hn heq
  intro k
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨hn v hv,hb v hv⟩
  · rintro ⟨h0,hk⟩
    obtain ⟨v,hv,heqv⟩ := he k.toNat (by omega)
    exact ⟨v,hv,by simpa only [Int.toNat_of_nonneg h0] using heqv⟩

/-- The cyclotomic coordinate factor yields an actual horizontal bar. -/
theorem uniformColumnImpliesBar (p : ℕ) (hp : p.Prime) (T : Finset Cell)
    (con : Connected (fun v => v ∈ T))
    (hn : ∀ v ∈ T, 0 ≤ v.1)
    (heq : cellProfile T Prod.fst = cyclotomic p ℤ) :
    ∃ y0 : ℤ, ∀ v : Cell, v ∈ T ↔ 0 ≤ v.1 ∧ v.1 < (p:ℤ) ∧ v.2=y0 := by
  obtain ⟨hb,he,hi⟩ := profileUniform p hp T Prod.fst hn heq
  have hinterval := profileUniformInterval p hp T Prod.fst hn heq
  have hne : ∃ v, v ∈ T := by
    obtain ⟨v,hv,_⟩ := he 0 hp.pos
    exact ⟨v,hv⟩
  apply uniform_x_bar con (fun a b ha hb h => hi a ha b hb h) hne 0 (p:ℤ)
  intro x
  constructor
  · rintro ⟨y,hy⟩
    exact (hinterval x).mp ⟨(x,y),hy,rfl⟩
  · intro hx
    obtain ⟨v,hv,hxv⟩ := (hinterval x).mpr hx
    obtain ⟨a,b⟩ := v
    change a=x at hxv
    subst a
    exact ⟨b,hv⟩

/-- The cyclotomic diagonal factor yields an actual ordered monotone path. -/
theorem uniformDiagonalImpliesPath (p : ℕ) (hp : p.Prime) (T : Finset Cell)
    (con : Connected (fun v => v ∈ T))
    (hn : ∀ v ∈ T, 0 ≤ level v)
    (heq : cellProfile T level = cyclotomic p ℤ) :
    ∃ f : ℤ → Cell,
      (∀ k, 0 ≤ k → k < (p:ℤ) → f k ∈ T ∧ level (f k)=k) ∧
      (∀ k, 0 ≤ k → k+1 < (p:ℤ) → Forward (f k) (f (k+1))) ∧
      (∀ v, v ∈ T → f (level v)=v) := by
  obtain ⟨hb,he,hi⟩ := profileUniform p hp T level hn heq
  exact ordered_monotone_path con (fun a b ha hb h => hi a ha b hb h) 0 p (profileUniformInterval p hp T level hn heq)

/-- A monomial projection of positive mass concentrates every cell on one level. -/
theorem profileMonomialConcentrated (T : Finset Cell) (proj : Cell → ℤ)
    (hn : ∀ v ∈ T, 0 ≤ proj v) (i : ℕ) (c : ℤ)
    (hm : cellProfile T proj=monomial i c) :
    ∀ v ∈ T, proj v=(i:ℤ) := by
  classical
  intro v hv
  have h : v ∈ T.filter (fun w => proj w=((proj v).toNat:ℤ)) :=
    Finset.mem_filter.mpr ⟨hv,(Int.toNat_of_nonneg (hn v hv)).symm⟩
  have hpos : 0 < (T.filter (fun w => proj w=((proj v).toNat:ℤ))).card :=
    Finset.card_pos.mpr ⟨v,h⟩
  have hc := profileCoeff T proj hn (proj v).toNat
  rw [hm,coeff_monomial] at hc
  by_cases he : (proj v).toNat=i
  · have hn0 := hn v hv
    omega
  · rw [if_neg (Ne.symm he)] at hc
    have hz : (T.filter (fun w => proj w=((proj v).toNat:ℤ))).card = 0 := by exact_mod_cast hc.symm
    rw [hz] at hpos
    omega

#print axioms profileUniformInterval
#print axioms uniformColumnImpliesBar
#print axioms uniformDiagonalImpliesPath
#print axioms profileMonomialConcentrated
end PrimeSquareMathlib

open Polynomial
open scoped BigOperators
namespace PrimeSquareMathlib

/-- Finite coverage via the actual bijective enumeration of placed cells. -/
theorem marginalCoverSum {p : ℕ} {S : Type*} [Fintype S]
    (e : Fin p × S ≃ Fin p × Fin p)
    (axis : Fin p × Fin p → ℕ)
    (P : Fin p → Polynomial ℤ)
    (hlocal : ∀ i, P i = ∑ c : S, X ^ axis (e (i,c))) :
    (∑ i, P i) = ∑ v : Fin p × Fin p, X ^ axis v := by
  classical
  simp_rw [hlocal]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp e (fun v => (X : Polynomial ℤ) ^ axis v)

/-- A normalized profile is translated after an arbitrary cell reindexing. -/
theorem marginalTranslate {S : Type*} [Fintype S] (r : S ≃ S)
    (f actual : S → ℕ) (k : ℕ)
    (h : ∀ c, actual c = f (r c) + k) :
    (∑ c, (X : Polynomial ℤ) ^ actual c) =
      (∑ c, (X : Polynomial ℤ) ^ f c)*X^k := by
  classical
  simp_rw [h,pow_add]
  rw [← Finset.sum_mul]
  exact congrArg (fun w : Polynomial ℤ => w * X^k)
    (Equiv.sum_comp r (fun c => (X : Polynomial ℤ)^f c))

/-- Actual signed coordinate placement; only natural offsets and reindexing need be chosen. -/
theorem normalizedPlacedCover {p : ℕ} {S : Type*} [Fintype S]
    (e : Fin p × S ≃ Fin p × Fin p)
    (axis : Fin p × Fin p → ℕ)
    (f : Fin p → S → ℕ) (offset : Fin p → ℕ) (r : Fin p → S ≃ S)
    (h : ∀ i c, axis (e (i,c)) = f i (r i c) + offset i) :
    (∑ i : Fin p, (∑ c : S, (X : Polynomial ℤ) ^ f i c)*X^(offset i)) =
       ∑ v : Fin p × Fin p, X ^ axis v := by
  apply marginalCoverSum e axis
  intro i
  symm
  exact marginalTranslate (r i) (f i) (fun c => axis (e (i,c))) (offset i) (h i)

/-- Sign reversal can be absorbed using the tile's central involution.
The normalized offset is nonnegative because a minimum cell is actually placed. -/
theorem signedCoordinateNormalization {S : Type*}
    (neg : S ≃ S) (raw : S → ℤ) (m t : ℤ) (flip : Bool)
    (actual : S → ℕ)
    (hneg : ∀ c, raw (neg c) = - raw c)
    (hmin : ∀ c, m ≤ raw c) (attain : ∃ c, raw c = m)
    (hactual : ∀ c, (actual c : ℤ) =
      (if flip then - raw c else raw c) + t) :
    ∃ (r : S ≃ S) (k : ℕ), ∀ c,
      actual c = (raw (r c)-m).toNat + k := by
  let r : S ≃ S := if flip then neg else Equiv.refl S
  have hr : ∀ c, raw (r c) = if flip then - raw c else raw c := by
    intro c
    cases flip <;> simp [r,hneg]
  obtain ⟨u,hu⟩ := attain
  have hu' : raw (r (r.symm u)) = m := by simpa only [Equiv.apply_symm_apply] using hu
  have hmt : 0 ≤ m+t := by
    have h := hactual (r.symm u)
    rw [← hr, hu'] at h
    omega
  refine ⟨r,(m+t).toNat,?_⟩
  intro c
  have h1 := hmin (r c)
  have h2 := hactual c
  rw [← hr] at h2
  omega

#print axioms signedCoordinateNormalization
#print axioms marginalCoverSum
#print axioms marginalTranslate
#print axioms normalizedPlacedCover
end PrimeSquareMathlib
namespace PrimeSquareMathlib
open Polynomial
open scoped BigOperators

theorem placementSumOfFn (F H : Polynomial ℤ) {p : ℕ} (f : Fin p → Bool × ℕ) :
    placementSum F H (List.ofFn f) =
      ∑ i, (if (f i).1 then H else F) * X^(f i).2 := by
  induction p with
  | zero => simp [placementSum]
  | succ p ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases h : f 0 with
    | mk tag k =>
      simp only [placementSum]
      rw [ih]

theorem boardFinX (p : ℕ) :
    (∑ v : Fin p × Fin p, (X : Polynomial ℤ)^v.1.val) = boardXProfile p := by
  unfold boardXProfile
  rw [Fintype.sum_prod_type, Finset.product_eq_sprod, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range]
  exact Fin.sum_univ_eq_sum_range (fun i => p • (X : Polynomial ℤ)^i) p

theorem boardFinY (p : ℕ) :
    (∑ v : Fin p × Fin p, (X : Polynomial ℤ)^v.2.val) = boardXProfile p := by
  rw [← boardFinX]
  exact Equiv.sum_comp (Equiv.prodComm (Fin p) (Fin p))
    (fun v => (X : Polynomial ℤ)^v.1.val)

/-- Both coordinate equations follow from a single finite cell placement equivalence.
Offsets and sign-absorption reindexings are derived from signedCoordinateNormalization. -/
theorem geometricAlignedCoordinate
    {p : ℕ} {S : Type*} [Fintype S] (hp : p.Prime) (hodd : p ≠ 2)
    (e : Fin p × S ≃ Fin p × Fin p)
    (sw : Fin p → Bool) (kx ky : Fin p → ℕ)
    (rx ry : Fin p → S ≃ S) (f g : S → ℕ)
    (hx : ∀ i c, (e (i,c)).1.val =
           (if sw i then g (rx i c) else f (rx i c)) + kx i)
    (hy : ∀ i c, (e (i,c)).2.val =
           (if sw i then f (ry i c) else g (ry i c)) + ky i)
    (hF : (∑ c : S, (X : Polynomial ℤ)^f c).eval 1=p)
    (hn : ∀ i, 0 ≤ (∑ c : S, (X : Polynomial ℤ)^f c).coeff i)
    (hdeg : (∑ c : S, (X : Polynomial ℤ)^f c).natDegree ≤ p-1) :
    (∀ i, sw i=true) ∨ (∀ i, sw i=false) ∨
    ((∃ j : ℕ, (∑ c : S, (X : Polynomial ℤ)^f c) = monomial j (p:ℤ)) ∨
     (∑ c : S, (X : Polynomial ℤ)^f c) = cyclotomic p ℤ) := by
  classical
  let F : Polynomial ℤ := ∑ c : S, X^f c
  let H : Polynomial ℤ := ∑ c : S, X^g c
  let xs := List.ofFn (fun i => (sw i,kx i))
  let ys := List.ofFn (fun i => (sw i,ky i))
  have hpx : placementSum F H xs = boardXProfile p := by
    rw [placementSumOfFn]
    rw [← boardFinX]
    apply marginalCoverSum e (fun v => v.1.val)
    intro i
    cases hsw : sw i <;> simp only [hsw,Bool.false_eq_true,if_false,if_true]
    · exact (marginalTranslate (rx i) f (fun c => (e (i,c)).1.val) (kx i)
        (by simpa [hsw] using hx i)).symm
    · exact (marginalTranslate (rx i) g (fun c => (e (i,c)).1.val) (kx i)
        (by simpa [hsw] using hx i)).symm
  have hpy : placementSum H F ys = boardXProfile p := by
    rw [placementSumOfFn]
    rw [← boardFinY]
    apply marginalCoverSum e (fun v => v.2.val)
    intro i
    cases hsw : sw i <;> simp only [hsw,Bool.false_eq_true,if_false,if_true]
    · exact (marginalTranslate (ry i) g (fun c => (e (i,c)).2.val) (ky i)
        (by simpa [hsw] using hy i)).symm
    · exact (marginalTranslate (ry i) f (fun c => (e (i,c)).2.val) (ky i)
        (by simpa [hsw] using hy i)).symm
  have hlen : xs.length=p := by simp [xs]
  have htags : xs.map Prod.fst = ys.map Prod.fst := by
    simp [xs,ys,List.map_ofFn,Function.comp_def]
  rcases alignedCoordinatePlacementLists p hp hodd F H xs ys hlen htags hpx hpy hF hn hdeg with h | h | h
  · exact Or.inl (fun i => h (sw i,kx i) (by simp [xs]; exact ⟨i,rfl,rfl⟩))
  · exact Or.inr (Or.inl (fun i => h (sw i,kx i) (by simp [xs]; exact ⟨i,rfl,rfl⟩)))
  · exact Or.inr (Or.inr h)

#print axioms placementSumOfFn
#print axioms boardFinX
#print axioms boardFinY
#print axioms geometricAlignedCoordinate
end PrimeSquareMathlib
namespace PrimeSquareMathlib
open Polynomial
open scoped BigOperators

/-- Fully derive normalized axis profiles from signed placements of a centrally
symmetric finite shape equipped with an enumerated covering of the board. -/
theorem signedGeometricAlignment {p : ℕ} {S : Type*} [Fintype S]
    (hp : p.Prime) (hodd : p ≠ 2)
    (e : Fin p × S ≃ Fin p × Fin p)
    (neg : S ≃ S) (rawF rawH : S → ℤ)
    (mF mH : ℤ)
    (hnegF : ∀ c, rawF (neg c) = -rawF c)
    (hnegH : ∀ c, rawH (neg c) = -rawH c)
    (hminF : ∀ c, mF ≤ rawF c) (hminH : ∀ c, mH ≤ rawH c)
    (attF : ∃ c, rawF c = mF) (attH : ∃ c, rawH c = mH)
    (sw flipX flipY : Fin p → Bool) (tx ty : Fin p → ℤ)
    (hx : ∀ i c, ((e (i,c)).1.val : ℤ) =
        (if flipX i then -(if sw i then rawH c else rawF c)
          else if sw i then rawH c else rawF c) + tx i)
    (hy : ∀ i c, ((e (i,c)).2.val : ℤ) =
        (if flipY i then -(if sw i then rawF c else rawH c)
          else if sw i then rawF c else rawH c) + ty i)
    :
    (∀ i, sw i=true) ∨ (∀ i, sw i=false) ∨
    ((∃ j : ℕ, (∑ c : S, (X : Polynomial ℤ)^(rawF c-mF).toNat) = monomial j (p:ℤ)) ∨
     (∑ c : S, (X : Polynomial ℤ)^(rawF c-mF).toNat) = cyclotomic p ℤ) := by
  classical
  let f : S → ℕ := fun c => (rawF c-mF).toNat
  let g : S → ℕ := fun c => (rawH c-mH).toNat
  have hxnorm : ∀ i, ∃ (rx : S ≃ S) (kx : ℕ), ∀ c,
    (e (i,c)).1.val = (if sw i then g (rx c) else f (rx c)) + kx := by
    intro i
    cases hsw : sw i
    · obtain ⟨r,k,h⟩ := signedCoordinateNormalization neg rawF mF (tx i) (flipX i)
        (fun c => (e (i,c)).1.val) hnegF hminF attF (by simpa [hsw] using hx i)
      exact ⟨r,k,by simpa [hsw,f] using h⟩
    · obtain ⟨r,k,h⟩ := signedCoordinateNormalization neg rawH mH (tx i) (flipX i)
        (fun c => (e (i,c)).1.val) hnegH hminH attH (by simpa [hsw] using hx i)
      exact ⟨r,k,by simpa [hsw,g] using h⟩
  have hynorm : ∀ i, ∃ (ry : S ≃ S) (ky : ℕ), ∀ c,
    (e (i,c)).2.val = (if sw i then f (ry c) else g (ry c)) + ky := by
    intro i
    cases hsw : sw i
    · obtain ⟨r,k,h⟩ := signedCoordinateNormalization neg rawH mH (ty i) (flipY i)
        (fun c => (e (i,c)).2.val) hnegH hminH attH (by simpa [hsw] using hy i)
      exact ⟨r,k,by simpa [hsw,g] using h⟩
    · obtain ⟨r,k,h⟩ := signedCoordinateNormalization neg rawF mF (ty i) (flipY i)
        (fun c => (e (i,c)).2.val) hnegF hminF attF (by simpa [hsw] using hy i)
      exact ⟨r,k,by simpa [hsw,f] using h⟩
  choose rx kx hx' using hxnorm
  choose ry ky hy' using hynorm
  have hc0 := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_fin] at hc0
  have hc : Fintype.card S = p := Nat.eq_of_mul_eq_mul_left hp.pos hc0
  let i0 : Fin p := ⟨0,hp.pos⟩
  have hspan : ∀ c, f c ≤ p-1 := by
    intro c
    cases hsw : sw i0
    · have h := hx' i0 ((rx i0).symm c)
      simp [hsw] at h
      have hb := (e (i0,(rx i0).symm c)).1.isLt
      omega
    · have h := hy' i0 ((ry i0).symm c)
      simp [hsw] at h
      have hb := (e (i0,(ry i0).symm c)).2.isLt
      omega
  have hm : (∑ c : S, (X : Polynomial ℤ)^f c).eval 1=p := by
    simp [eval_finset_sum,hc]
  have hn : ∀ i, 0 ≤ (∑ c : S, (X : Polynomial ℤ)^f c).coeff i := by
    intro i
    rw [finset_sum_coeff]
    apply Finset.sum_nonneg
    intro c _
    simp only [coeff_X_pow]
    split <;> norm_num
  have hd : (∑ c : S, (X : Polynomial ℤ)^f c).natDegree ≤ p-1 := by
    apply natDegree_sum_le_of_forall_le
    intro c _
    simpa using hspan c
  exact geometricAlignedCoordinate hp hodd e sw kx ky rx ry f g hx' hy' hm hn hd

#print axioms signedGeometricAlignment
end PrimeSquareMathlib
