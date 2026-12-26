import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega
namespace CornerHall
open Finset
theorem replicated_hall {I R C : Type*} [Fintype I] [Nonempty I] [Fintype C]
    (compat : R → C → Prop) (F : I × R → I × C)
    (hinj : Function.Injective F) (hcompat : ∀ q, compat q.2 (F q).2) :
    ∃ f : R → C, Function.Injective f ∧ ∀ r, compat r (f r) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective compat).mp
  intro A
  let N : Finset C := univ.filter fun c => ∃ r ∈ A, compat r c
  have h : (univ.product A : Finset (I × R)).card ≤
      (univ.product N : Finset (I × C)).card := by
    apply card_le_card_of_injOn F
    · intro q hq
      have hq' := mem_product.mp (show q ∈ (univ.product A : Finset (I × R)) from hq)
      show F q ∈ (univ.product N : Finset (I × C))
      exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, q.2, hq'.2, hcompat q⟩⟩
    · exact hinj.injOn
  change (univ ×ˢ A : Finset (I × R)).card ≤ (univ ×ˢ N : Finset (I × C)).card at h
  rw [card_product, card_product, card_univ] at h
  exact Nat.le_of_mul_le_mul_left h Fintype.card_pos
#print axioms replicated_hall
end CornerHall

namespace CornerGeo
abbrev Cell := ℤ × ℤ
def quad (z : Cell) : Finset Cell :=
  {z, (z.1-1,z.2), (z.1,z.2-1), (z.1-1,z.2-1)}
def Concave (P : Finset Cell) (z : Cell) : Prop := (quad z ∩ P).card = 3
def Convex (P : Finset Cell) (z : Cell) : Prop := (quad z ∩ P).card = 1
def Board (p : ℕ) (x : Cell) : Prop := 0≤x.1 ∧ x.1<(p:ℤ) ∧ 0≤x.2 ∧ x.2<(p:ℤ)
theorem quad_card (z : Cell) : (quad z).card = 4 := by
  rcases z with ⟨x,y⟩
  unfold quad
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [Prod.mk.injEq] <;> omega
theorem concave_missing {P : Finset Cell} {z : Cell} (h : Concave P z) :
    ∃ m, quad z \ P = {m} := by
  apply Finset.card_eq_one.mp
  have hc := Finset.card_inter_add_card_sdiff (quad z) P
  rw [quad_card] at hc
  unfold Concave at h
  omega

theorem concave_interior {p : ℕ} {P : Finset Cell} {z : Cell}
    (hb : ∀ x∈P, Board p x) (h : Concave P z) :
    ∀ x∈quad z, Board p x := by
  obtain ⟨m,hm⟩ := concave_missing h
  have unique (a b : Cell) (ha : a∈quad z) (hb' : b∈quad z)
      (hna : a∉P) (hnb : b∉P) : a=b := by
    have h1 : a∈quad z \ P := Finset.mem_sdiff.mpr ⟨ha,hna⟩
    have h2 : b∈quad z \ P := Finset.mem_sdiff.mpr ⟨hb',hnb⟩
    rw [hm,Finset.mem_singleton] at h1 h2
    exact h1.trans h2.symm
  rcases z with ⟨u,v⟩
  have hu0 : 0<u := by
    by_contra! hn
    have he := unique (u-1,v) (u-1,v-1) (by simp [quad]) (by simp [quad])
      (fun hp => by have := (hb _ hp).1; simp at this; omega)
      (fun hp => by have := (hb _ hp).1; simp at this; omega)
    have := congrArg Prod.snd he
    simp at this
    omega
  have hu1 : u<(p:ℤ) := by
    by_contra! hn
    have he := unique (u,v) (u,v-1) (by simp [quad]) (by simp [quad])
      (fun hp => by have := (hb _ hp).2.1; simp at this; omega)
      (fun hp => by have := (hb _ hp).2.1; simp at this; omega)
    have := congrArg Prod.snd he
    simp at this
    omega
  have hv0 : 0<v := by
    by_contra! hn
    have he := unique (u,v-1) (u-1,v-1) (by simp [quad]) (by simp [quad])
      (fun hp => by have := (hb _ hp).2.2.1; simp at this; omega)
      (fun hp => by have := (hb _ hp).2.2.1; simp at this; omega)
    have := congrArg Prod.fst he
    simp at this
    omega
  have hv1 : v<(p:ℤ) := by
    by_contra! hn
    have he := unique (u,v) (u-1,v) (by simp [quad]) (by simp [quad])
      (fun hp => by have := (hb _ hp).2.2.2; simp at this; omega)
      (fun hp => by have := (hb _ hp).2.2.2; simp at this; omega)
    have := congrArg Prod.fst he
    simp at this
    omega
  intro x hx
  simp [quad] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> simp [Board] <;> omega

theorem actual_corner_partner {p : ℕ} (tiles : Fin p → Finset Cell)
    (hb : ∀ i x, x∈tiles i → Board p x)
    (hc : ∀ x, Board p x → ∃ j, x∈tiles j)
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    {i : Fin p} {z : Cell} (hr : Concave (tiles i) z) :
    ∃ j, i≠j ∧ Convex (tiles j) z := by
  obtain ⟨m,hm⟩ := concave_missing hr
  have hm' : m∈quad z \ tiles i := by rw [hm]; simp
  have hquad := (Finset.mem_sdiff.mp hm').1
  have hmissing := (Finset.mem_sdiff.mp hm').2
  obtain ⟨j,hj⟩ := hc m (concave_interior (hb i) hr m hquad)
  have hij : i≠j := by intro h; subst j; exact hmissing hj
  refine ⟨j,hij,?_⟩
  have hsing : quad z ∩ tiles j = {m} := by
    ext w
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · intro hw
      have hn : w∉tiles i := fun hi => Finset.disjoint_left.mp (hd i j hij) hi hw.2
      have hx : w∈quad z \ tiles i := Finset.mem_sdiff.mpr ⟨hw.1,hn⟩
      rw [hm,Finset.mem_singleton] at hx
      exact hx
    · rintro rfl
      exact ⟨hquad,hj⟩
  simp [Convex,hsing]

theorem concave_owner_unique {p : ℕ} (tiles : Fin p → Finset Cell)
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    {i j : Fin p} {z : Cell} (hi : Concave (tiles i) z) (hj : Concave (tiles j) z) :
    i=j := by
  by_contra hn
  have hdis : Disjoint (quad z ∩ tiles i) (quad z ∩ tiles j) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact Finset.disjoint_left.mp (hd i j hn) (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hw').2
  have hsub : (quad z ∩ tiles i) ∪ (quad z ∩ tiles j) ⊆ quad z := by
    intro w hw
    rcases Finset.mem_union.mp hw with h|h <;> exact (Finset.mem_inter.mp h).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,quad_card] at hle
  unfold Concave at hi hj
  omega
#print axioms actual_corner_partner
#print axioms concave_owner_unique
def flipC (f : Bool) (a : ℤ) : ℤ := if f then -a else a
def flipV (f : Bool) (a : ℤ) : ℤ := if f then 1-a else a
def mappedCell (s fx fy : Bool) (t z : Cell) : Cell :=
  if s then (t.1+flipC fx z.2,t.2+flipC fy z.1)
  else (t.1+flipC fx z.1,t.2+flipC fy z.2)
def mappedVertex (s fx fy : Bool) (t z : Cell) : Cell :=
  if s then (t.1+flipV fx z.2,t.2+flipV fy z.1)
  else (t.1+flipV fx z.1,t.2+flipV fy z.2)

theorem mappedCell_inj (s fx fy : Bool) (t : Cell) :
    Function.Injective (mappedCell s fx fy t) := by
  intro a b h
  rcases a with ⟨a1,a2⟩; rcases b with ⟨b1,b2⟩; rcases t with ⟨t1,t2⟩
  cases s <;> cases fx <;> cases fy <;>
    simp [mappedCell,flipC,Prod.mk.injEq] at h ⊢ <;> omega

theorem mappedVertex_inj (s fx fy : Bool) (t : Cell) :
    Function.Injective (mappedVertex s fx fy t) := by
  intro a b h
  rcases a with ⟨a1,a2⟩; rcases b with ⟨b1,b2⟩; rcases t with ⟨t1,t2⟩
  cases s <;> cases fx <;> cases fy <;>
    simp [mappedVertex,flipV,Prod.mk.injEq] at h ⊢ <;> omega

theorem mappedVertex_surj (s fx fy : Bool) (t : Cell) :
    Function.Surjective (mappedVertex s fx fy t) := by
  intro z
  refine ⟨if s then (flipV fy (z.2-t.2),flipV fx (z.1-t.1))
    else (flipV fx (z.1-t.1),flipV fy (z.2-t.2)),?_⟩
  rcases z with ⟨z1,z2⟩; rcases t with ⟨t1,t2⟩
  cases s <;> cases fx <;> cases fy <;>
    simp [mappedVertex,flipV]

theorem map_quad (s fx fy : Bool) (t z : Cell) :
    (quad z).image (mappedCell s fx fy t) = quad (mappedVertex s fx fy t z) := by
  rcases t with ⟨t1,t2⟩; rcases z with ⟨z1,z2⟩
  ext w
  rcases w with ⟨w1,w2⟩
  cases s <;> cases fx <;> cases fy <;>
    simp [quad,mappedCell,mappedVertex,flipC,flipV,Finset.image_insert,
      Finset.image_singleton,Prod.mk.injEq] <;> omega

theorem corner_count_transport (s fx fy : Bool) (t z : Cell) (P : Finset Cell) :
    (quad (mappedVertex s fx fy t z) ∩ P.image (mappedCell s fx fy t)).card =
      (quad z ∩ P).card := by
  rw [←map_quad,←Finset.image_inter _ _ (mappedCell_inj s fx fy t),
    Finset.card_image_of_injective _ (mappedCell_inj s fx fy t)]
#print axioms corner_count_transport
def cornerSup (P : Finset Cell) : Finset Cell :=
  P.biUnion fun x => {x,(x.1+1,x.2),(x.1,x.2+1),(x.1+1,x.2+1)}

instance (P : Finset Cell) : DecidablePred (Convex P) :=
  fun z => inferInstanceAs (Decidable ((quad z ∩ P).card = 1))

theorem convex_corners_finite (P : Finset Cell) :
    ∀ z, z∈(cornerSup P).filter (Convex P) ↔ Convex P z := by
  classical
  intro z
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp h
  have hw' : w∈quad z ∩ P := by rw [hw]; simp
  refine Finset.mem_biUnion.mpr ⟨w,(Finset.mem_inter.mp hw').2,?_⟩
  have hq := (Finset.mem_inter.mp hw').1
  rcases z with ⟨z1,z2⟩; rcases w with ⟨w1,w2⟩
  simp [quad,Prod.mk.injEq] at hq
  simp [Prod.mk.injEq]
  omega

def Compatible (P : Finset Cell) (r c : Cell) : Prop :=
  ∃ (s fx fy s' fx' fy' : Bool) (t t' : Cell),
    Disjoint (P.image (mappedCell s fx fy t)) (P.image (mappedCell s' fx' fy' t')) ∧
    mappedVertex s fx fy t r = mappedVertex s' fx' fy' t' c

theorem tiling_corner_hall {p : ℕ} (hp : 0<p) (P : Finset Cell)
    (tiles : Fin p → Finset Cell)
    (s fx fy : Fin p → Bool) (t : Fin p → Cell)
    (ht : ∀ i, tiles i = P.image (mappedCell (s i) (fx i) (fy i) (t i)))
    (hb : ∀ i x, x∈tiles i → Board p x)
    (hc : ∀ x, Board p x → ∃ j, x∈tiles j)
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j)) :
    ∃ f : {z // Concave P z} → {z // Convex P z},
      Function.Injective f ∧ ∀ r, Compatible P r.1 (f r).1 := by
  classical
  let R := {z // Concave P z}
  let C := {z // Convex P z}
  let _ : Fintype C := Fintype.ofFinset ((cornerSup P).filter (Convex P)) (convex_corners_finite P)
  let _ : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  let V (i : Fin p) := mappedVertex (s i) (fx i) (fy i) (t i)
  have hR (i : Fin p) (r : R) : Concave (tiles i) (V i r.1) := by
    unfold Concave
    rw [ht i,corner_count_transport]
    exact r.2
  have hC (i : Fin p) (c : Cell) (h : Convex (tiles i) (V i c)) : Convex P c := by
    unfold Convex at *
    rw [ht i,corner_count_transport] at h
    exact h
  have hpartner (q : Fin p × R) :
      ∃ w : Fin p × C, q.1≠w.1 ∧ V q.1 q.2.1 = V w.1 w.2.1 := by
    obtain ⟨j,hij,hcv⟩ := actual_corner_partner tiles hb hc hd (hR q.1 q.2)
    obtain ⟨c,he⟩ := mappedVertex_surj (s j) (fx j) (fy j) (t j) (V q.1 q.2.1)
    have hv : Convex (tiles j) (V j c) := by
      change Convex (tiles j) (mappedVertex (s j) (fx j) (fy j) (t j) c)
      rw [he]; exact hcv
    exact ⟨(j,⟨c,hC j c hv⟩),hij,he.symm⟩
  choose F hF using hpartner
  apply CornerHall.replicated_hall (fun r c => Compatible P r.1 c.1) F
  · intro a b hab
    have hEq : V a.1 a.2.1 = V b.1 b.2.1 := by rw [(hF a).2,(hF b).2,hab]
    have hRa := hR a.1 a.2
    have hRb := hR b.1 b.2
    rw [← hEq] at hRb
    have hi := concave_owner_unique tiles hd hRa hRb
    apply Prod.ext hi
    apply Subtype.ext
    have he' : V a.1 a.2.1 = V a.1 b.2.1 := by rw [←hi] at hEq; exact hEq
    exact mappedVertex_inj (s a.1) (fx a.1) (fy a.1) (t a.1) he'
  · intro q
    refine ⟨s q.1,fx q.1,fy q.1,s (F q).1,fx (F q).1,fy (F q).1,t q.1,t (F q).1,?_,(hF q).2⟩
    rw [←ht q.1,←ht (F q).1]
    exact hd q.1 (F q).1 (hF q).1
#print axioms tiling_corner_hall
theorem signed_congruent_tiling_corner_hall {p : ℕ} (hp : 0<p) (P : Finset Cell)
    (tiles : Fin p → Finset Cell)
    (hcong : ∀ i, ∃ (shift : Cell) (sx sy : ℤ) (swap : Bool),
      (sx=1 ∨ sx= -1) ∧ (sy=1 ∨ sy= -1) ∧
      ∀ y : Cell, y∈tiles i ↔ ∃ x∈P,
        let coords := if swap then (x.2,x.1) else x
        y=(shift.1+sx*coords.1,shift.2+sy*coords.2))
    (hb : ∀ i x, x∈tiles i → Board p x)
    (hc : ∀ x, Board p x → ∃ j, x∈tiles j)
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j)) :
    ∃ f : {z // Concave P z} → {z // Convex P z},
      Function.Injective f ∧ ∀ r, Compatible P r.1 (f r).1 := by
  classical
  choose shift sx sy s hsx hsy hmap using hcong
  let fx (i : Fin p) := decide (sx i = -1)
  let fy (i : Fin p) := decide (sy i = -1)
  apply tiling_corner_hall hp P tiles s fx fy shift _ hb hc hd
  intro i
  have h (x : Cell) :
      mappedCell (s i) (fx i) (fy i) (shift i) x =
        (let coords := if s i then (x.2,x.1) else x
         ((shift i).1+sx i*coords.1,(shift i).2+sy i*coords.2)) := by
    rcases hsx i with hx|hx <;> rcases hsy i with hy|hy <;>
      cases s i <;> simp [mappedCell,flipC,fx,fy,hx,hy]
  ext y
  rw [hmap i y,Finset.mem_image]
  constructor <;> rintro ⟨x,hx,he⟩ <;> refine ⟨x,hx,?_⟩
  · rw [h]; exact he.symm
  · rw [h] at he; exact he.symm
#print axioms signed_congruent_tiling_corner_hall
end CornerGeo

