import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Cast.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace GridCut
abbrev Cell := ℤ × ℤ
def Board (p:ℕ) (z:Cell) : Prop := 0≤z.1∧z.1<(p:ℤ)∧0≤z.2∧z.2<(p:ℤ)
end GridCut
namespace PrimeCheckerboardMembership
def toCell (ab : ℕ × ℕ) : ℤ × ℤ := ((ab.1:ℤ),(ab.2:ℤ))

theorem toCellInj : Function.Injective toCell := by
  intro a b h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    change (a.1:ℤ)=(b.1:ℤ) at hx
    exact_mod_cast hx
  · have hy := congrArg Prod.snd h
    change (a.2:ℤ)=(b.2:ℤ) at hy
    exact_mod_cast hy

def board (p : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range p).product (Finset.range p)).image toCell

theorem board_mem (p : ℕ) (z : ℤ × ℤ) :
    z ∈ board p ↔ 0 ≤ z.1 ∧ z.1 < (p:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p:ℤ) := by
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp ha
    rw [Finset.mem_range] at h1 h2
    dsimp [toCell]
    omega
  · intro hz
    apply Finset.mem_image.mpr
    refine ⟨(z.1.toNat,z.2.toNat), ?_, ?_⟩
    · apply Finset.mem_product.mpr
      constructor <;> apply Finset.mem_range.mpr <;> omega
    · apply Prod.ext <;> dsimp [toCell] <;> omega

end PrimeCheckerboardMembership

namespace PrimeVertexCurvature
open scoped BigOperators
open GridCut PrimeCheckerboardMembership
def quad (v : Cell) : Finset Cell :=
  ({v.1-1,v.1}:Finset ℤ) ×ˢ ({v.2-1,v.2}:Finset ℤ)

theorem quad_card (v : Cell) : (quad v).card=4 := by
  unfold quad
  rw [Finset.card_product,Finset.card_pair (by omega),Finset.card_pair (by omega)]

theorem board_quad_card_cases (p : ℕ) (v : Cell) :
    let k := (quad v∩board p).card
    k=0∨k=1∨k=2∨k=4 := by
  dsimp only
  let X := ({v.1-1,v.1}:Finset ℤ).filter (fun x=>0≤x∧x<(p:ℤ))
  let Y := ({v.2-1,v.2}:Finset ℤ).filter (fun y=>0≤y∧y<(p:ℤ))
  have he : quad v∩board p = X ×ˢ Y := by
    ext z
    simp only [quad,Finset.mem_inter,Finset.mem_product,board_mem,X,Y,Finset.mem_filter]
    tauto
  have hx : X.card≤2 := by
    unfold X
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair (by omega)])
  have hy : Y.card≤2 := by
    unfold Y
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair (by omega)])
  rw [he,Finset.card_product]
  have hx' : X.card=0∨X.card=1∨X.card=2 := by omega
  have hy' : Y.card=0∨Y.card=1∨Y.card=2 := by omega
  rcases hx' with h|h|h <;> rcases hy' with h'|h'|h' <;> simp [h,h']


end PrimeVertexCurvature
namespace PrimeVertexCurvature
open scoped BigOperators
open GridCut PrimeCheckerboardMembership

/-- Directional curvature records a singleton quadrant positively and
the complementary triple negatively. Its difference is a finer version of
the scalar curvature at the vertex. -/
def dirCurv (Q S : Finset Cell) (z : Cell) : ℤ :=
  (if S = {z} then 1 else 0) - (if S = Q.erase z then 1 else 0)

/-- Local cancellation: a complementary triple can occur only in a full
board quadrant, and forces a matching singleton in another tile. -/
theorem directional_partition {ι : Type*} [Fintype ι]
    (Q R : Finset Cell) (z : Cell)
    (hQ : Q.card = 4) (hz : z ∈ Q) (hRQ : R ⊆ Q)
    (hRcard : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 ∨ R.card = 4)
    (S : ι → Finset Cell)
    (hsub : ∀ i, S i ⊆ R)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hcover : ∀ x ∈ R, ∃ i, x ∈ S i) :
    (if R = {z} then (1:ℤ) else 0) ≤ ∑ i,dirCurv Q (S i) z := by
  classical
  let P : ι → ℤ := fun i => if S i = {z} then 1 else 0
  let N : ι → ℤ := fun i => if S i = Q.erase z then 1 else 0
  have hP (i : ι) : 0 ≤ P i := by dsimp [P]; split_ifs <;> omega
  have hN (i : ι) : 0 ≤ N i := by dsimp [N]; split_ifs <;> omega
  have hcard : (Q.erase z).card = 3 := by
    rw [Finset.card_erase_of_mem hz, hQ]
  have hNuniq (i : ι) (hi : S i = Q.erase z) :
      ∀ j, j ≠ i → S j ≠ Q.erase z := by
    intro j hji hj
    obtain ⟨x,hx⟩ : (Q.erase z).Nonempty := by
      apply Finset.card_pos.mp
      omega
    exact (Finset.disjoint_left.mp (hd j i hji)) (by rwa [hj]) (by rwa [hi])
  have hsplit : (∑ i,dirCurv Q (S i) z) = (∑ i,P i) - ∑ i,N i := by
    unfold dirCurv P N
    rw [Finset.sum_sub_distrib]
  rw [hsplit]
  by_cases hn : ∃ i, S i = Q.erase z
  · obtain ⟨i,hi⟩ := hn
    have hRge : 3 ≤ R.card := by
      rw [← hcard, ← hi]
      exact Finset.card_le_card (hsub i)
    have hRc : R.card = 4 := by rcases hRcard with h|h|h|h <;> omega
    have hEq : R = Q := Finset.eq_of_subset_of_card_le hRQ (by omega)
    have hzR : z ∈ R := by rwa [hEq]
    obtain ⟨j,hj⟩ := hcover z hzR
    have hji : j ≠ i := by
      intro e
      subst j
      rw [hi] at hj
      exact (Finset.mem_erase.mp hj).1 rfl
    have hjS : S j = {z} := by
      ext x
      constructor
      · intro hx
        apply Finset.mem_singleton.mpr
        by_contra hne
        have hxQ : x ∈ Q := hRQ (hsub j hx)
        have hxI : x ∈ S i := by
          rw [hi]
          exact Finset.mem_erase.mpr ⟨hne,hxQ⟩
        exact (Finset.disjoint_left.mp (hd j i hji)) hx hxI
      · intro hx
        have e := Finset.mem_singleton.mp hx
        subst x
        exact hj
    have hNs : (∑ j,N j) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [N,hi]
      · intro j _ hji
        simp [N,hNuniq i hi j hji]
      · simp
    have hPs : 1 ≤ ∑ j,P j := by
      have h := Finset.single_le_sum (s := (Finset.univ : Finset ι))
        (fun k _ => hP k) (Finset.mem_univ j)
      simpa [P,hjS] using h
    have hnot : R ≠ {z} := by
      intro e
      rw [e,Finset.card_singleton] at hRc
      omega
    simp [hnot,hNs]
    omega
  · have hNs : (∑ i,N i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hne : S i ≠ Q.erase z := fun he => hn ⟨i,he⟩
      simp [N,hne]
    rw [hNs,sub_zero]
    by_cases hc : R = {z}
    · have hzR : z ∈ R := by simp [hc]
      obtain ⟨j,hj⟩ := hcover z hzR
      have hjS : S j = {z} := by
        apply Finset.Subset.antisymm
        · rw [← hc]
          exact hsub j
        · exact Finset.singleton_subset_iff.mpr hj
      have h := Finset.single_le_sum (s := (Finset.univ : Finset ι))
        (fun k _ => hP k) (Finset.mem_univ j)
      simpa [hc,P,hjS] using h
    · simp [hc]
      exact Finset.sum_nonneg (fun i _ => hP i)

/-- Actual four-cell neighborhood reduction. Choose the cell z at the
desired physical quadrant of vertex v. No no-pinch premise required. -/
theorem actual_directional_curvature {p : ℕ}
    (tiles : Fin p → Finset Cell)
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃i,z∈tiles i)↔Board p z) (v z : Cell)
    (hz : z ∈ quad v) :
    (if quad v ∩ board p = {z} then (1:ℤ) else 0) ≤
      ∑ i : Fin p, dirCurv (quad v) (tiles i ∩ quad v) z := by
  apply directional_partition (quad v) (quad v ∩ board p) z
  · exact quad_card v
  · exact hz
  · exact Finset.inter_subset_left
  · exact board_quad_card_cases p v
  · intro i x hx
    obtain ⟨ht,hq⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hq,(board_mem p x).mpr ((hb x).mp ⟨i,ht⟩)⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.disjoint_left.mp (hd i j hij))
        (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
  · intro x hx
    obtain ⟨i,hi⟩ := (hb x).mpr ((board_mem p x).mp (Finset.mem_inter.mp hx).2)
    exact ⟨i,Finset.mem_inter.mpr ⟨hi,(Finset.mem_inter.mp hx).1⟩⟩

/-- Sum over a selected vertex residue set; z(v) chooses the same
physical quadrant at each vertex. -/
theorem directional_curvature_set {p : ℕ}
    (tiles : Fin p → Finset Cell)
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃i,z∈tiles i)↔Board p z) (V : Finset Cell)
    (z : Cell → Cell) (hz : ∀ v ∈ V, z v ∈ quad v) :
    (∑ v∈V,if quad v ∩ board p = {z v} then (1:ℤ) else 0) ≤
      ∑ i : Fin p, ∑ v∈V, dirCurv (quad v) (tiles i ∩ quad v) (z v) := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun v hv => actual_directional_curvature tiles hd hb v (z v) (hz v hv))

end PrimeVertexCurvature
#print axioms PrimeVertexCurvature.directional_partition
#print axioms PrimeVertexCurvature.actual_directional_curvature
#print axioms PrimeVertexCurvature.directional_curvature_set

