import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Int.Units
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace GridCut
abbrev Cell := ℤ × ℤ
abbrev Edge := Cell × Cell

def Adj (a b : Cell) : Prop :=
  |a.1-b.1|+|a.2-b.2|=1

def sig (b : Bool) : ℤ := if b then -1 else 1

theorem sig_sq (b : Bool) : sig b * sig b = 1 := by cases b <;> decide

theorem bool_eq_of_true_iff {a b : Bool} (h : (a=true ↔ b=true)) : a=b := by
  cases a <;> cases b <;> simp_all

def Quad (z a : Cell) : Bool := decide (z.1 < a.1 ∧ a.2 < z.2)

def V (z : Cell) (e : Edge) : Bool := decide (
  z.1 < e.1.1 ∧ z.1 < e.2.1 ∧
  ((e.1.2 < z.2 ∧ z.2 ≤ e.2.2) ∨
    (e.2.2 < z.2 ∧ z.2 ≤ e.1.2)))

def H (z : Cell) (e : Edge) : Bool := decide (
  e.1.2 < z.2 ∧ e.2.2 < z.2 ∧
  ((e.1.1 ≤ z.1 ∧ z.1 < e.2.1) ∨
    (e.2.1 ≤ z.1 ∧ z.1 < e.1.1)))

theorem adj_cases (a b : Cell) (h : Adj a b) :
    (a.1 = b.1 ∧ (a.2+1=b.2 ∨ b.2+1=a.2)) ∨
    (a.2 = b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1)) := by
  unfold Adj at h
  by_cases hx : 0 ≤ a.1-b.1 <;> by_cases hy : 0 ≤ a.2-b.2
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
    omega
  · rw [abs_of_nonneg hx, abs_of_nonpos (by omega : a.2-b.2≤0)] at h
    omega
  · rw [abs_of_nonpos (by omega : a.1-b.1≤0), abs_of_nonneg hy] at h
    omega
  · rw [abs_of_nonpos (by omega : a.1-b.1≤0),
      abs_of_nonpos (by omega : a.2-b.2≤0)] at h
    omega

/-- Boundary of the southeast quadrant is the two rays; a grid edge
cannot cross both. -/
theorem cut_identity (z a b : Cell) (ha : Adj a b) :
    sig (V z (a,b)) * sig (H z (a,b)) =
      sig (Quad z a) * sig (Quad z b) := by
  rcases adj_cases a b ha with ⟨hx,_⟩|⟨hy,_⟩
  · unfold V H Quad sig
    simp only [hx, decide_eq_true_eq]
    split_ifs <;> norm_num at * <;> omega
  · unfold V H Quad sig
    simp only [hy, decide_eq_true_eq]
    split_ifs <;> norm_num at * <;> omega

/-- Moving one step east through a point not on the walk cannot change
the vertical ray parity. -/
theorem V_east (z a b : Cell) (ha : Adj a b)
    (h1 : a.1 ≠ z.1+1 ∨ a.2 ≠ z.2)
    (h2 : b.1 ≠ z.1+1 ∨ b.2 ≠ z.2) :
    V z (a,b) = V (z.1+1,z.2) (a,b) := by
  rcases adj_cases a b ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · unfold V
    simp only [hx]
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega
  · unfold V
    simp only [hy]
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega

/-- Moving one step north through a point not on the walk cannot change
the horizontal ray parity. -/
theorem H_north (z a b : Cell) (ha : Adj a b)
    (h1 : a.1 ≠ z.1 ∨ a.2 ≠ z.2)
    (h2 : b.1 ≠ z.1 ∨ b.2 ≠ z.2) :
    H z (a,b) = H (z.1,z.2+1) (a,b) := by
  rcases adj_cases a b ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · unfold H
    simp only [hx]
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega
  · unfold H
    simp only [hy]
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega

end GridCut


namespace GridCut

def prodRay (f : Edge→Bool) (l : List Edge) : ℤ := (l.map (fun e => sig (f e))).prod

def prodCut (f : Cell→Bool) (l : List Edge) : ℤ :=
  (l.map (fun e => sig (f e.1)*sig (f e.2))).prod

theorem prodRay_square (f : Edge→Bool) (l : List Edge) :
    prodRay f l * prodRay f l = 1 := by
  induction l with
  | nil => simp [prodRay]
  | cons e l ih =>
    simp only [prodRay, List.map_cons, List.prod_cons] at *
    rw [mul_mul_mul_comm, sig_sq, ih, one_mul]

theorem prod_cut_identity (l : List Edge) (z : Cell)
    (hadj : ∀ e∈l, Adj e.1 e.2) :
    prodRay (V z) l * prodRay (H z) l = prodCut (Quad z) l := by
  induction l with
  | nil => simp [prodRay,prodCut]
  | cons e l ih =>
    have he := cut_identity z e.1 e.2 (hadj e (by simp))
    have ht := ih (fun a ha => hadj a (by simp [ha]))
    simp only [prodRay,prodCut,List.map_cons,List.prod_cons] at *
    rw [mul_mul_mul_comm, he, ht]

structure Chain (a b : Cell) where
  edges : List Edge
  valid : ∀ e∈edges, Adj e.1 e.2
  telescoping : ∀ f : Cell→Bool, prodCut f edges = sig (f a)*sig (f b)

def Chain.nil (a : Cell) : Chain a a where
  edges := []
  valid := by simp
  telescoping := by intro f; simp [prodCut,sig_sq]

def Chain.single (a b : Cell) (h : Adj a b) : Chain a b where
  edges := [(a,b)]
  valid := by intro e he; simp at he; subst e; exact h
  telescoping := by intro f; simp [prodCut]

def Chain.append {a b c : Cell} (A : Chain a b) (B : Chain b c) : Chain a c where
  edges := A.edges ++ B.edges
  valid := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact A.valid e h
    · exact B.valid e h
  telescoping := by
    intro f
    unfold prodCut
    rw [List.map_append,List.prod_append]
    change prodCut f A.edges * prodCut f B.edges = _
    rw [A.telescoping,B.telescoping]
    calc
      _ = (sig (f b)*sig (f b))*(sig (f a)*sig (f c)) := by ring
      _ = _ := by rw [sig_sq,one_mul]

theorem closed_ray_eq {a : Cell} (C : Chain a a) (z : Cell) :
    prodRay (V z) C.edges = prodRay (H z) C.edges := by
  have hp := prod_cut_identity C.edges z C.valid
  rw [C.telescoping,sig_sq] at hp
  calc
    _ = prodRay (V z) C.edges *
        (prodRay (V z) C.edges * prodRay (H z) C.edges) := by rw [hp,mul_one]
    _ = (prodRay (V z) C.edges * prodRay (V z) C.edges) *
        prodRay (H z) C.edges := by rw [mul_assoc]
    _ = _ := by rw [prodRay_square,one_mul]

def Avoid {a b : Cell} (C : Chain a b) (z : Cell) : Prop :=
  ∀ e∈C.edges, e.1≠z ∧ e.2≠z

theorem prodRay_congr (l : List Edge) (f g : Edge→Bool)
    (h : ∀ e∈l, f e = g e) : prodRay f l = prodRay g l := by
  induction l with
  | nil => simp [prodRay]
  | cons e l ih =>
    simp only [prodRay,List.map_cons,List.prod_cons] at *
    rw [h e (by simp), ih (fun e he => h e (by simp [he]))]

theorem chain_V_east {a b : Cell} (C : Chain a b) (z : Cell)
    (h : Avoid C (z.1+1,z.2)) :
    prodRay (V z) C.edges = prodRay (V (z.1+1,z.2)) C.edges := by
  apply prodRay_congr
  intro e he
  obtain ⟨h1,h2⟩ := h e he
  apply V_east z e.1 e.2 (C.valid e he)
  · by_contra! hn
    exact h1 (Prod.ext hn.1 hn.2)
  · by_contra! hn
    exact h2 (Prod.ext hn.1 hn.2)

theorem chain_H_north {a b : Cell} (C : Chain a b) (z : Cell)
    (h : Avoid C z) :
    prodRay (H z) C.edges = prodRay (H (z.1,z.2+1)) C.edges := by
  apply prodRay_congr
  intro e he
  obtain ⟨h1,h2⟩ := h e he
  apply H_north z e.1 e.2 (C.valid e he)
  · by_contra! hn
    exact h1 (Prod.ext hn.1 hn.2)
  · by_contra! hn
    exact h2 (Prod.ext hn.1 hn.2)

theorem closed_ray_step {a : Cell} (C : Chain a a) (z w : Cell)
    (ha : Adj z w) (hz : Avoid C z) (hw : Avoid C w) :
    prodRay (V z) C.edges = prodRay (V w) C.edges := by
  rcases adj_cases z w ha with ⟨hx,hy|hy⟩|⟨hy,hx|hx⟩
  · have hEq : w = (z.1,z.2+1) := Prod.ext hx.symm hy.symm
    have h := chain_H_north C z hz
    rw [← hEq] at h
    rw [closed_ray_eq,closed_ray_eq]
    exact h
  · have hEq : z = (w.1,w.2+1) := Prod.ext hx hy.symm
    have h := chain_H_north C w hw
    rw [← hEq] at h
    rw [closed_ray_eq,closed_ray_eq]
    exact h.symm
  · have hEq : w = (z.1+1,z.2) := Prod.ext hx.symm hy.symm
    have h := chain_V_east C z (hEq ▸ hw)
    rw [← hEq] at h
    exact h
  · have hEq : z = (w.1+1,w.2) := Prod.ext hx.symm hy
    have h := chain_V_east C w (hEq ▸ hz)
    rw [← hEq] at h
    exact h.symm

end GridCut


namespace GridCut

def On {a b : Cell} (C : Chain a b) (P : Cell→Prop) : Prop :=
  ∀ e∈C.edges, P e.1 ∧ P e.2

theorem on_mono {a b : Cell} {C : Chain a b} {P Q : Cell→Prop}
    (h : On C P) (hPQ : ∀ z, P z → Q z) : On C Q := by
  intro e he
  exact ⟨hPQ _ (h e he).1, hPQ _ (h e he).2⟩

theorem on_append {a b c : Cell} {A : Chain a b} {B : Chain b c} {P : Cell→Prop}
    (ha : On A P) (hb : On B P) : On (A.append B) P := by
  intro e he
  change e∈A.edges++B.edges at he
  rcases List.mem_append.mp he with h|h
  · exact ha e h
  · exact hb e h

theorem on_single {a b : Cell} (h : Adj a b) {P : Cell→Prop}
    (ha : P a) (hb : P b) : On (Chain.single a b h) P := by
  intro e he
  change e∈[(a,b)] at he
  simp at he
  subst e
  exact ⟨ha,hb⟩

theorem chain_of_walk {P : Cell→Prop} {a b : Cell}
    (h : Relation.ReflTransGen (fun a b : Cell => P a ∧ P b ∧ Adj a b) a b) :
    ∃ C : Chain a b, On C P := by
  induction h with
  | refl =>
    exact ⟨Chain.nil a, by intro e he; simp [Chain.nil] at he⟩
  | @tail z w _ e ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨C.append (Chain.single z w e.2.2), on_append hC (on_single e.2.2 e.1 e.2.1)⟩

end GridCut

namespace GridCut

theorem prodRay_one (l : List Edge) (f : Edge→Bool)
    (h : ∀ e∈l, f e=false) : prodRay f l=1 := by
  induction l with
  | nil => simp [prodRay]
  | cons e l ih =>
    have he := h e (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [prodRay,List.map_cons,List.prod_cons] at *
    rw [he,ht]
    rfl

def markV (a b z : Cell) : Bool := decide (z.2=0 ∧ a.1≤z.1 ∧ z.1<b.1)
def markH (a b z : Cell) : Bool := decide (a.1≤z.1 ∧ z.1<b.1)
def adjV {a b : Cell} (C : Chain a b) (z : Cell) : ℤ :=
  prodRay (V z) C.edges * sig (markV a b z)
def adjH {a b : Cell} (C : Chain a b) (z : Cell) : ℤ :=
  prodRay (H z) C.edges * sig (markH a b z)

/-- Analytic correction for a path closed outside bottom wall (same side)
or around bottom-left corner. No straight-chain construction needed. -/
theorem endpoint_marks (a b z : Cell)
    (ha : 0≤a.2) (hb : b.2=0) (hab : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0) (hzx : 0≤z.1) (hzy : 0≤z.2) :
    (sig (Quad z a)*sig (Quad z b)) *
       (sig (markV a b z)*sig (markH a b z)) = 1 := by
  unfold Quad markV markH sig
  simp only [decide_eq_true_eq]
  split_ifs <;> norm_num at * <;> omega

theorem adj_ray_eq {a b : Cell} (C : Chain a b) (z : Cell)
    (ha : 0≤a.2) (hb : b.2=0) (hab : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0) (hzx : 0≤z.1) (hzy : 0≤z.2) :
    adjV C z = adjH C z := by
  have hp := prod_cut_identity C.edges z C.valid
  rw [C.telescoping] at hp
  have he : adjV C z * adjH C z = 1 := by
    unfold adjV adjH
    rw [mul_mul_mul_comm,hp]
    exact endpoint_marks a b z ha hb hab hside hzx hzy
  have hs : adjV C z * adjV C z = 1 := by
    unfold adjV
    rw [mul_mul_mul_comm,prodRay_square,sig_sq,mul_one]
  calc
    _ = adjV C z * (adjV C z * adjH C z) := by rw [he,mul_one]
    _ = (adjV C z * adjV C z) * adjH C z := by rw [mul_assoc]
    _ = _ := by rw [hs,one_mul]

theorem markV_east (a b z : Cell)
    (ha : a.2=0 ∨ a.1=0) (hb : b.2=0) (hz : 0≤z.1)
    (h1 : (z.1+1,z.2) ≠ a) (h2 : (z.1+1,z.2) ≠ b) :
    markV a b z = markV a b (z.1+1,z.2) := by
  have h1' : z.1+1≠a.1 ∨ z.2≠a.2 := by
    by_contra! hn
    exact h1 (Prod.ext hn.1 hn.2)
  have h2' : z.1+1≠b.1 ∨ z.2≠b.2 := by
    by_contra! hn
    exact h2 (Prod.ext hn.1 hn.2)
  unfold markV
  apply bool_eq_of_true_iff
  simp only [decide_eq_true_eq]
  omega

def Good {a b : Cell} (C : Chain a b) (z : Cell) : Prop :=
  0≤z.1 ∧ 0≤z.2 ∧ z≠a ∧ z≠b ∧ Avoid C z

theorem adj_east {a b : Cell} (C : Chain a b) (z : Cell)
    (ha : a.2=0 ∨ a.1=0) (hb : b.2=0)
    (hz : Good C z) (hw : Good C (z.1+1,z.2)) :
    adjV C z = adjV C (z.1+1,z.2) := by
  unfold adjV
  rw [chain_V_east C z hw.2.2.2.2, markV_east a b z ha hb hz.1 hw.2.2.1 hw.2.2.2.1]

theorem adj_north {a b : Cell} (C : Chain a b) (z : Cell)
    (ha : 0≤a.2) (hb : b.2=0) (hab : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0)
    (hz : Good C z) (hw : Good C (z.1,z.2+1)) :
    adjV C z = adjV C (z.1,z.2+1) := by
  rw [adj_ray_eq C z ha hb hab hside hz.1 hz.2.1,
      adj_ray_eq C (z.1,z.2+1) ha hb hab hside hw.1 hw.2.1]
  unfold adjH
  rw [chain_H_north C z hz.2.2.2.2]
  rfl

theorem adj_step {a b : Cell} (C : Chain a b) (z w : Cell)
    (ha : 0≤a.2) (hb : b.2=0) (hab : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0)
    (hadj : Adj z w) (hz : Good C z) (hw : Good C w) :
    adjV C z = adjV C w := by
  rcases adj_cases z w hadj with ⟨hx,hy|hy⟩|⟨hy,hx|hx⟩
  · have he : w=(z.1,z.2+1) := Prod.ext hx.symm hy.symm
    exact he ▸ adj_north C z ha hb hab hside hz (he ▸ hw)
  · have he : z=(w.1,w.2+1) := Prod.ext hx hy.symm
    exact he ▸ (adj_north C w ha hb hab hside hw (he ▸ hz)).symm
  · have he : w=(z.1+1,z.2) := Prod.ext hx.symm hy.symm
    exact he ▸ adj_east C z hside hb hz (he ▸ hw)
  · have he : z=(w.1+1,w.2) := Prod.ext hx.symm hy
    exact he ▸ (adj_east C w hside hb hw (he ▸ hz)).symm

theorem gap_mark {a b : Cell} (C : Chain a b) (g : ℤ)
    (h : On C (fun z => 0≤z.2)) (hg : a.1≤g ∧ g<b.1) :
    adjV C (g,0) = -1 := by
  have hV : prodRay (V (g,0)) C.edges=1 := by
    apply prodRay_one
    intro e he
    have h1 := (h e he).1
    have h2 := (h e he).2
    unfold V
    simp
    omega
  unfold adjV markV
  rw [hV]
  simp [sig,hg.1,hg.2]

theorem adj_above {a b : Cell} (C : Chain a b) (z : Cell)
    (h : On C (fun x => x.2<z.2)) (hz : 0<z.2) :
    adjV C z=1 := by
  have hV : prodRay (V z) C.edges=1 := by
    apply prodRay_one
    intro e he
    have h1 := (h e he).1
    have h2 := (h e he).2
    unfold V
    simp
    omega
  unfold adjV markV
  rw [hV]
  simp [sig,ne_of_gt hz]

theorem adj_right {a b : Cell} (C : Chain a b) (z : Cell)
    (h : On C (fun x => x.1≤z.1)) (hz : b.1≤z.1) :
    adjV C z=1 := by
  have hV : prodRay (V z) C.edges=1 := by
    apply prodRay_one
    intro e he
    have h1 := (h e he).1
    have h2 := (h e he).2
    unfold V
    simp
    omega
  unfold adjV markV
  rw [hV]
  simp [sig,not_lt_of_ge hz]

theorem adj_left {a b : Cell} (C : Chain a b) (z : Cell)
    (ha : 0≤a.2) (hb : b.2=0) (hab : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0) (hzx : 0≤z.1) (hzy : 0≤z.2)
    (h : On C (fun x => z.1<x.1)) (hz : z.1<a.1) :
    adjV C z=1 := by
  rw [adj_ray_eq C z ha hb hab hside hzx hzy]
  have hH : prodRay (H z) C.edges=1 := by
    apply prodRay_one
    intro e he
    have h1 := (h e he).1
    have h2 := (h e he).2
    unfold H
    simp
    omega
  unfold adjH markH
  rw [hH]
  simp [sig,not_le_of_gt hz]

end GridCut


namespace GridCut

def Board (p : ℕ) (z : Cell) : Prop :=
  0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ)

/-- Bottom contact gap or missing bottom-left corner traps a component
strictly smaller in both bbox dimensions than a congruent tile.
The common maximum-span hypothesis is automatic from D4 congruence. -/
theorem no_bottom_gap_or_corner
    {p : ℕ} (tiles : Fin p → Finset Cell) (i : Fin p)
    (ht : ∀ j, ∀ a∈tiles j, ∀ b∈tiles j,
      Relation.ReflTransGen (fun a b : Cell => a∈tiles j ∧ b∈tiles j ∧ Adj a b) a b)
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z, (∃ j, z∈tiles j) ↔ Board p z)
    (l r t : ℤ)
    (_hl : 0≤l) (_hr : r<(p:ℤ)) (htop : t+1<(p:ℤ))
    (hsideRoom : 0<l ∨ r+1<(p:ℤ))
    (hbox : ∀ z∈tiles i, l≤z.1 ∧ z.1≤r ∧ 0≤z.2 ∧ z.2≤t)
    (hspan : ∀ j, ∃ u∈tiles j, ∃ v∈tiles j,
      max (r-l) t ≤ |u.1-v.1| ∨ max (r-l) t ≤ |u.2-v.2|)
    (a b : Cell) (ha : a∈tiles i) (hb' : b∈tiles i)
    (haby : b.2=0) (habx : a.1<b.1)
    (hside : a.2=0 ∨ a.1=0)
    (g : ℤ) (hga : a.1≤g) (hgb : g<b.1)
    (hgB : Board p (g,0)) :
    (g,0)∈tiles i := by
  by_contra hg
  obtain ⟨C,hC⟩ := chain_of_walk (ht i a ha b hb')
  have haya : 0≤a.2 := (hbox a ha).2.2.1
  let Q : Cell→Prop := fun z => Board p z ∧ z∉tiles i ∧ adjV C z = -1
  have hgood : ∀ z, Board p z → z∉tiles i → Good C z := by
    intro z hz hn
    refine ⟨hz.1,hz.2.2.1,?_,?_,?_⟩
    · intro he
      exact hn (he ▸ ha)
    · intro he
      exact hn (he ▸ hb')
    · intro e he
      exact ⟨fun heq => hn (heq ▸ (hC e he).1),
        fun heq => hn (heq ▸ (hC e he).2)⟩
  have hQgap : Q (g,0) := by
    refine ⟨hgB,hg,gap_mark C g ?_ ⟨hga,hgb⟩⟩
    exact on_mono hC (fun z hz => (hbox z hz).2.2.1)
  have hclose : ∀ z, Q z → ∀ w, Board p w → w∉tiles i → Adj z w → Q w := by
    intro z hz w hw hn hadj
    refine ⟨hw,hn,?_⟩
    exact (adj_step C z w haya haby habx hside hadj (hgood z hz.1 hz.2.1)
      (hgood w hw hn)).symm.trans hz.2.2
  have hQbox : ∀ z, Q z → l≤z.1 ∧ z.1≤r ∧ 0≤z.2 ∧ z.2≤t := by
    intro z hz
    have hB := hz.1
    have hV := hz.2.2
    refine ⟨?_,?_,hB.2.2.1,?_⟩
    · by_contra! hn
      have he := adj_left C z haya haby habx hside hB.1 hB.2.2.1
        (on_mono hC (fun x hx => by have hh := hbox x hx; omega))
        (by have hh := hbox a ha; omega)
      omega
    · by_contra! hn
      have he := adj_right C z
        (on_mono hC (fun x hx => by have hh := hbox x hx; omega))
        (by have hh := hbox b hb'; omega)
      omega
    · by_contra! hn
      have he := adj_above C z
        (on_mono hC (fun x hx => by have hh := hbox x hx; omega))
        (by have hh := hbox a ha; omega)
      omega
  have hQt : ∀ z, Q z → z.2<t := by
    intro z hz
    have hx := hQbox z hz
    by_contra! hn
    have hEq : z.2=t := by omega
    let w : Cell := (z.1,z.2+1)
    have hB : Board p w := by
      have h := hz.1
      unfold Board w at *
      omega
    have hN : w∉tiles i := by
      intro hw
      have h := hbox w hw
      dsimp [w] at h
      omega
    have hA : Adj z w := by simp [Adj,w]
    have hQw := hQbox w (hclose z hz w hB hN hA)
    dsimp [w] at hQw
    omega
  have hQl : 0<l → ∀ z, Q z → l<z.1 := by
    intro hl' z hz
    have hx := hQbox z hz
    by_contra! hn
    let w : Cell := (z.1-1,z.2)
    have hB : Board p w := by
      have h := hz.1
      unfold Board w at *
      omega
    have hN : w∉tiles i := by
      intro hw
      have h := hbox w hw
      dsimp [w] at h
      omega
    have hA : Adj z w := by simp [Adj,w]
    have hQw := hQbox w (hclose z hz w hB hN hA)
    dsimp [w] at hQw
    omega
  have hQr : r+1<(p:ℤ) → ∀ z, Q z → z.1<r := by
    intro hr' z hz
    have hx := hQbox z hz
    by_contra! hn
    let w : Cell := (z.1+1,z.2)
    have hB : Board p w := by
      have h := hz.1
      unfold Board w at *
      omega
    have hN : w∉tiles i := by
      intro hw
      have h := hbox w hw
      dsimp [w] at h
      omega
    have hA : Adj z w := by simp [Adj,w]
    have hQw := hQbox w (hclose z hz w hB hN hA)
    dsimp [w] at hQw
    omega
  have hsmall (u v : Cell) (hu : Q u) (hv : Q v) :
      |u.1-v.1| < max (r-l) t ∧ |u.2-v.2| < max (r-l) t := by
    have huB := hQbox u hu
    have hvB := hQbox v hv
    have huT := hQt u hu
    have hvT := hQt v hv
    have hx : |u.1-v.1| < r-l := by
      rcases hsideRoom with h|h
      · have huL := hQl h u hu
        have hvL := hQl h v hv
        by_cases hs : 0≤u.1-v.1
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.1-v.1≤0)]; omega
      · have huR := hQr h u hu
        have hvR := hQr h v hv
        by_cases hs : 0≤u.1-v.1
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.1-v.1≤0)]; omega
    have hy : |u.2-v.2| < t := by
      by_cases hs : 0≤u.2-v.2
      · rw [abs_of_nonneg hs]; omega
      · rw [abs_of_nonpos (by omega : u.2-v.2≤0)]; omega
    exact ⟨hx.trans_le (le_max_left _ _),hy.trans_le (le_max_right _ _)⟩
  obtain ⟨j,hj⟩ := (hb (g,0)).mpr hgB
  have hji : j≠i := by
    intro he
    exact hg (he ▸ hj)
  have hwhole : ∀ z∈tiles j, Q z := by
    intro z hz
    have hwalk := ht j (g,0) hj z hz
    induction hwalk with
    | refl => exact hQgap
    | @tail u v _ e ih =>
      exact hclose u (ih e.1) v ((hb v).mp ⟨j,e.2.1⟩)
        (fun hvi => (Finset.disjoint_left.mp (hd j i hji)) e.2.1 hvi) e.2.2
  obtain ⟨u,hu,v,hv,hs⟩ := hspan j
  have h := hsmall u v (hwhole u hu) (hwhole v hv)
  omega

end GridCut


-- Verified complete general bottom gap/corner theorem, Lean4.33.1 pinned Mathlib,
-- -DwarningAsError=true direct stdin exit0, standard axioms only.


namespace GridCut

def Coord (v : Bool) (z : Cell) : ℤ := if v then z.2 else z.1

def Connected (P : Finset Cell) : Prop :=
  ∀ a∈P, ∀ b∈P,
    Relation.ReflTransGen (fun a b : Cell => a∈P ∧ b∈P ∧ Adj a b) a b

def Straight (P : Finset Cell) : Prop :=
  (∃ x:ℤ, ∀ z∈P, z.1=x) ∨ (∃ y:ℤ, ∀ z∈P, z.2=y)

def Congruent (P T : Finset Cell) : Prop :=
  ∃ (shift : Cell) (sx sy : ℤ) (swap : Bool),
    (sx=1 ∨ sx= -1) ∧ (sy=1 ∨ sy= -1) ∧
    ∀ y : Cell, y∈T ↔ ∃ x∈P,
      let coords := if swap then (x.2,x.1) else x
      y=(shift.1+sx*coords.1,shift.2+sy*coords.2)

def PairSpan (a b : Cell) : ℤ := max |a.1-b.1| |a.2-b.2|

def CommonSpan {p : ℕ} (tiles : Fin p→Finset Cell) : Prop :=
  ∀ i j, ∀ a∈tiles i, ∀ b∈tiles i,
    ∃ c∈tiles j, ∃ d∈tiles j, PairSpan a b=PairSpan c d

def Narrow {p : ℕ} (tiles : Fin p→Finset Cell) : Prop :=
  ∀ i, ∀ a∈tiles i, ∀ b∈tiles i,
    |a.1-b.1|<(p:ℤ)-1 ∧ |a.2-b.2|<(p:ℤ)-1

theorem common_span_of_congruent {p : ℕ} (tiles : Fin p→Finset Cell)
    (hc : ∀ i j, Congruent (tiles i) (tiles j)) : CommonSpan tiles := by
  intro i j a ha b hb
  obtain ⟨shift,sx,sy,swap,hx,hy,hm⟩ := hc i j
  let f : Cell→Cell := fun x =>
    let coords := if swap then (x.2,x.1) else x
    (shift.1+sx*coords.1,shift.2+sy*coords.2)
  refine ⟨f a,(hm (f a)).mpr ⟨a,ha,rfl⟩,f b,(hm (f b)).mpr ⟨b,hb,rfl⟩,?_⟩
  have habs (c s u v : ℤ) (hs : s=1∨s= -1) :
      |(c+s*u)-(c+s*v)|=|u-v| := by
    calc
      _ = |s*(u-v)| := by congr 1; ring
      _ = _ := by
        rcases hs with h|h
        · simp [h]
        · simp [h,abs_sub_comm]
  cases swap
  · change max |a.1-b.1| |a.2-b.2| = max
      |(shift.1+sx*a.1)-(shift.1+sx*b.1)| |(shift.2+sy*a.2)-(shift.2+sy*b.2)|
    rw [habs _ _ _ _ hx,habs _ _ _ _ hy]
  · change max |a.1-b.1| |a.2-b.2| = max
      |(shift.1+sx*a.2)-(shift.1+sx*b.2)| |(shift.2+sy*a.1)-(shift.2+sy*b.1)|
    rw [habs _ _ _ _ hx,habs _ _ _ _ hy,max_comm]

theorem coord_step_le (v : Bool) (a b : Cell) (h : Adj a b) :
    Coord v b ≤ Coord v a+1 := by
  rcases adj_cases a b h with ⟨hx,hy⟩|⟨hy,hx⟩ <;>
    cases v <;> simp [Coord] <;> omega

theorem projection_between {P : Finset Cell} (ht : Connected P)
    (v : Bool) (a b : Cell) (ha : a∈P) (hb : b∈P)
    (k : ℤ) (hlo : Coord v a≤k) (hhi : k≤Coord v b) :
    ∃ z∈P, Coord v z=k := by
  by_contra! hn
  have ha' : Coord v a<k := by have h := hn a ha; omega
  have hwalk := ht a ha b hb
  have hstay : ∀ w : Cell,
      Relation.ReflTransGen (fun a b : Cell => a∈P ∧ b∈P ∧ Adj a b) a w →
      Coord v w<k := by
    intro w hw
    induction hw with
    | refl => exact ha'
    | @tail z w _ e ih =>
      have hs := coord_step_le v z w e.2.2
      have hn' := hn w e.2.1
      omega
  exact (not_lt_of_ge hhi) (hstay b hwalk)

theorem board_coord {p : ℕ} {z : Cell} (h : Board p z) (v : Bool) :
    0≤Coord v z ∧ Coord v z<(p:ℤ) := by
  cases v
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.2.1,h.2.2.2⟩

theorem straight_of_full_span {p : ℕ} {P : Finset Cell}
    (hcard : P.card=p) (ht : Connected P)
    (_hboard : ∀ z∈P, Board p z)
    (v : Bool) (a b : Cell) (ha : a∈P) (hb : b∈P)
    (hlo : Coord v a=0) (hhi : Coord v b=(p:ℤ)-1) :
    Straight P := by
  classical
  let R : Finset ℤ := (Finset.range p).image (fun n : ℕ => (n:ℤ))
  have hR : R.card=p := by
    unfold R
    rw [Finset.card_image_of_injective _]
    · simp
    · intro x y h
      change (x:ℤ)=(y:ℤ) at h
      exact_mod_cast h
  have hsub : R⊆P.image (Coord v) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    have hnp := Finset.mem_range.mp hn
    obtain ⟨z,hz,he⟩ := projection_between ht v a b ha hb (n:ℤ)
      (by rw [hlo]; omega) (by rw [hhi]; omega)
    exact Finset.mem_image.mpr ⟨z,hz,he⟩
  have hc : (P.image (Coord v)).card=P.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s:=P) (f:=Coord v)
    omega
  have hinj : Set.InjOn (Coord v) (↑P : Set Cell) := Finset.card_image_iff.mp hc
  have hstep : ∀ x∈P, ∀ y∈P, Adj x y → Coord (!v) x=Coord (!v) y := by
    intro x hx y hy hxy
    have h : Coord v x=Coord v y ∨ Coord (!v) x=Coord (!v) y := by
      rcases adj_cases x y hxy with ⟨h1,_⟩|⟨h2,_⟩ <;>
        cases v <;> simp [Coord] <;> omega
    rcases h with h|h
    · rw [hinj hx hy h]
    · exact h
  have hconst : ∀ z∈P, Coord (!v) z=Coord (!v) a := by
    intro z hz
    have hw := ht a ha z hz
    have hstay : ∀ w : Cell,
        Relation.ReflTransGen (fun a b : Cell => a∈P ∧ b∈P ∧ Adj a b) a w →
        Coord (!v) w=Coord (!v) a := by
      intro w hr
      induction hr with
      | refl => rfl
      | @tail u w _ e ih =>
        exact (hstep u e.1 w e.2.1 e.2.2).symm.trans ih
    exact hstay z hw
  cases v
  · exact Or.inr ⟨a.2,by simpa [Coord] using hconst⟩
  · exact Or.inl ⟨a.1,by simpa [Coord] using hconst⟩

theorem coord_narrow_of_nonstraight {p : ℕ} {P : Finset Cell}
    (hcard : P.card=p) (ht : Connected P)
    (hboard : ∀ z∈P, Board p z) (hns : ¬Straight P)
    (v : Bool) (a b : Cell) (ha : a∈P) (hb : b∈P) :
    |Coord v a-Coord v b|<(p:ℤ)-1 := by
  by_contra! hn
  have h1 := board_coord (hboard a ha) v
  have h2 := board_coord (hboard b hb) v
  by_cases h : 0≤Coord v a-Coord v b
  · rw [abs_of_nonneg h] at hn
    exact hns (straight_of_full_span hcard ht hboard v b a hb ha (by omega) (by omega))
  · rw [abs_of_nonpos (by omega : Coord v a-Coord v b≤0)] at hn
    exact hns (straight_of_full_span hcard ht hboard v a b ha hb (by omega) (by omega))

theorem narrow_of_nonstraight {p : ℕ} (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i, Connected (tiles i))
    (hb : ∀ z, (∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∀ i, ¬Straight (tiles i)) : Narrow tiles := by
  intro i a ha b hb'
  have hboard : ∀ z∈tiles i, Board p z := fun z hz => (hb z).mp ⟨i,hz⟩
  exact ⟨coord_narrow_of_nonstraight (hcard i) (ht i) hboard (hns i) false a b ha hb',
    coord_narrow_of_nonstraight (hcard i) (ht i) hboard (hns i) true a b ha hb'⟩

/-- Derived span witnesses from actual extrema; no explicit bbox hypothesis
remains in the bottom gap/corner lemma once narrow/common span hold. -/
theorem bottom_gap_from_invariants {p : ℕ} (tiles : Fin p→Finset Cell)
    (ht : ∀ j, Connected (tiles j))
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles)
    (i : Fin p) (a b : Cell) (ha : a∈tiles i) (hb' : b∈tiles i)
    (haby : b.2=0) (habx : a.1<b.1) (hside : a.2=0∨a.1=0)
    (g : ℤ) (hga : a.1≤g) (hgb : g<b.1)
    (hgB : Board p (g,0)) : (g,0)∈tiles i := by
  classical
  let X := (tiles i).image Prod.fst
  let Y := (tiles i).image Prod.snd
  have hX : X.Nonempty := ⟨a.1,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  have hY : Y.Nonempty := ⟨a.2,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  let l := X.min' hX
  let r := X.max' hX
  let t := Y.max' hY
  obtain ⟨xl,hxl,hl⟩ := Finset.mem_image.mp (Finset.min'_mem X hX)
  obtain ⟨xr,hxr,hr⟩ := Finset.mem_image.mp (Finset.max'_mem X hX)
  obtain ⟨yt,hyt,ht'⟩ := Finset.mem_image.mp (Finset.max'_mem Y hY)
  have hbox : ∀ z∈tiles i, l≤z.1 ∧ z.1≤r ∧ 0≤z.2 ∧ z.2≤t := by
    intro z hz
    have hx : z.1∈X := Finset.mem_image.mpr ⟨z,hz,rfl⟩
    have hy : z.2∈Y := Finset.mem_image.mpr ⟨z,hz,rfl⟩
    exact ⟨Finset.min'_le X _ hx,Finset.le_max' X _ hx,
      ((hb z).mp ⟨i,hz⟩).2.2.1,Finset.le_max' Y _ hy⟩
  have hbl := (hb xl).mp ⟨i,hxl⟩
  have hbr := (hb xr).mp ⟨i,hxr⟩
  unfold Board at hbl hbr
  change xl.1=l at hl
  change xr.1=r at hr
  change yt.2=t at ht'
  have hln : 0≤l := by omega
  have hrn : r<(p:ℤ) := by omega
  have hLR : r-l<(p:ℤ)-1 := by
    have h := (hn i xr hxr xl hxl).1
    change xr.1=r at hr
    change xl.1=l at hl
    rw [hr,hl] at h
    exact (le_abs_self _).trans_lt h
  have htop : t+1<(p:ℤ) := by
    have h := (hn i yt hyt b hb').2
    change yt.2=t at ht'
    rw [ht',haby,sub_zero] at h
    have hh := le_abs_self t
    omega
  have hroom : 0<l ∨ r+1<(p:ℤ) := by omega
  have hpair : ∃ u∈tiles i, ∃ v∈tiles i, max (r-l) t ≤ PairSpan u v := by
    by_cases h : r-l≤t
    · refine ⟨yt,hyt,b,hb',?_⟩
      rw [max_eq_right h]
      unfold PairSpan
      change yt.2=t at ht'
      rw [ht',haby,sub_zero]
      exact (le_abs_self _).trans (le_max_right _ _)
    · refine ⟨xr,hxr,xl,hxl,?_⟩
      rw [max_eq_left (by omega : t≤r-l)]
      unfold PairSpan
      change xr.1=r at hr
      change xl.1=l at hl
      rw [hr,hl]
      exact (le_abs_self _).trans (le_max_left _ _)
  obtain ⟨u,hu,v,hv,huv⟩ := hpair
  have hspan : ∀ j, ∃ c∈tiles j,∃ d∈tiles j,
      max (r-l) t≤|c.1-d.1| ∨ max (r-l) t≤|c.2-d.2| := by
    intro j
    obtain ⟨c,hc',d,hd',he⟩ := hc i j u hu v hv
    have h := huv
    rw [he] at h
    unfold PairSpan at h
    exact ⟨c,hc',d,hd',le_max_iff.mp h⟩
  exact no_bottom_gap_or_corner tiles i ht hd hb l r t hln hrn htop hroom
    hbox hspan a b ha hb' haby habx hside g hga hgb hgB

end GridCut


namespace GridCut

def Flip (p : ℕ) (f : Bool) (x : ℤ) : ℤ :=
  if f then (p:ℤ)-1-x else x

def BMove (p : ℕ) (swap fx fy : Bool) (z : Cell) : Cell :=
  (Flip p fx (Coord swap z),Flip p fy (Coord (!swap) z))

theorem abs_flip_diff (p : ℕ) (f : Bool) (x y : ℤ) :
    |Flip p f x-Flip p f y|=|x-y| := by
  cases f
  · rfl
  · change |((p:ℤ)-1-x)-((p:ℤ)-1-y)|=|x-y|
    rw [show ((p:ℤ)-1-x)-((p:ℤ)-1-y)= -(x-y) by ring,abs_neg]

theorem BMove_inj (p : ℕ) (s fx fy : Bool) :
    Function.Injective (BMove p s fx fy) := by
  intro a b h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  cases s <;> cases fx <;> cases fy <;>
    simp [BMove,Flip,Coord] at hx hy <;> exact Prod.ext (by omega) (by omega)

theorem BMove_surj (p : ℕ) (s fx fy : Bool) :
    Function.Surjective (BMove p s fx fy) := by
  intro z
  refine ⟨BMove p s (if s then fy else fx) (if s then fx else fy) z,?_⟩
  cases s <;> cases fx <;> cases fy <;>
    apply Prod.ext <;> simp [BMove,Flip,Coord]

theorem BMove_board (p : ℕ) (s fx fy : Bool) (z : Cell) :
    Board p (BMove p s fx fy z) ↔ Board p z := by
  cases s <;> cases fx <;> cases fy <;> simp [BMove,Flip,Coord,Board] <;> omega

theorem BMove_adj (p : ℕ) (s fx fy : Bool) (a b : Cell) :
    Adj (BMove p s fx fy a) (BMove p s fx fy b) ↔ Adj a b := by
  unfold Adj BMove
  simp only [abs_flip_diff]
  cases s <;> simp [Coord,add_comm]

theorem BMove_span (p : ℕ) (s fx fy : Bool) (a b : Cell) :
    PairSpan (BMove p s fx fy a) (BMove p s fx fy b)=PairSpan a b := by
  unfold PairSpan BMove
  simp only [abs_flip_diff]
  cases s <;> simp [Coord,max_comm]

def Moved {p : ℕ} (tiles : Fin p→Finset Cell) (s fx fy : Bool) : Fin p→Finset Cell :=
  fun i => (tiles i).image (BMove p s fx fy)

theorem moved_connected {p : ℕ} (tiles : Fin p→Finset Cell)
    (ht : ∀ i, Connected (tiles i)) (s fx fy : Bool) :
    ∀ i, Connected (Moved tiles s fx fy i) := by
  intro i u hu v hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  let f := BMove p s fx fy
  have hw := ht i a ha b hb
  have hmap : ∀ w : Cell,
      Relation.ReflTransGen (fun a b : Cell => a∈tiles i ∧ b∈tiles i ∧ Adj a b) a w →
      Relation.ReflTransGen (fun a b : Cell =>
        a∈Moved tiles s fx fy i ∧ b∈Moved tiles s fx fy i ∧ Adj a b) (f a) (f w) := by
    intro w hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u w _ e ih =>
      exact ih.tail ⟨Finset.mem_image.mpr ⟨u,e.1,rfl⟩,
        Finset.mem_image.mpr ⟨w,e.2.1,rfl⟩,(BMove_adj p s fx fy u w).mpr e.2.2⟩
  exact hmap b hw

theorem moved_disjoint {p : ℕ} (tiles : Fin p→Finset Cell)
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j)) (s fx fy : Bool) :
    ∀ i j,i≠j→Disjoint (Moved tiles s fx fy i) (Moved tiles s fx fy j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha,haz⟩ := Finset.mem_image.mp hz
  obtain ⟨b,hb,hbz⟩ := Finset.mem_image.mp hz'
  have he := BMove_inj p s fx fy (haz.trans hbz.symm)
  exact (Finset.disjoint_left.mp (hd i j hij)) ha (he ▸ hb)

theorem moved_cover {p : ℕ} (tiles : Fin p→Finset Cell)
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z) (s fx fy : Bool) :
    ∀ z,(∃ i,z∈Moved tiles s fx fy i) ↔ Board p z := by
  intro z
  obtain ⟨x,rfl⟩ := BMove_surj p s fx fy z
  rw [BMove_board]
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := hz
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hi
    have he' := BMove_inj p s fx fy he
    exact (hb x).mp ⟨i,he' ▸ hy⟩
  · intro hz
    obtain ⟨i,hi⟩ := (hb x).mpr hz
    exact ⟨i,Finset.mem_image.mpr ⟨x,hi,rfl⟩⟩

theorem moved_narrow {p : ℕ} (tiles : Fin p→Finset Cell)
    (hn : Narrow tiles) (s fx fy : Bool) : Narrow (Moved tiles s fx fy) := by
  intro i a ha b hb
  obtain ⟨a0,ha0,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b0,hb0,rfl⟩ := Finset.mem_image.mp hb
  have h := hn i a0 ha0 b0 hb0
  unfold BMove
  simp only [abs_flip_diff]
  cases s
  · simpa [Coord] using h
  · simpa [Coord] using And.intro h.2 h.1

theorem moved_common {p : ℕ} (tiles : Fin p→Finset Cell)
    (hc : CommonSpan tiles) (s fx fy : Bool) : CommonSpan (Moved tiles s fx fy) := by
  intro i j a ha b hb
  obtain ⟨a0,ha0,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b0,hb0,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c,hc',d,hd',he⟩ := hc i j a0 ha0 b0 hb0
  exact ⟨BMove p s fx fy c,Finset.mem_image.mpr ⟨c,hc',rfl⟩,
    BMove p s fx fy d,Finset.mem_image.mpr ⟨d,hd',rfl⟩,by simpa only [BMove_span] using he⟩

def Level (p : ℕ) (high : Bool) : ℤ := if high then (p:ℤ)-1 else 0

theorem flip_level (p : ℕ) (h : Bool) : Flip p h (Level p h)=0 := by
  cases h <;> simp [Flip,Level]

theorem moved_mem_iff {p : ℕ} (tiles : Fin p→Finset Cell)
    (s fx fy : Bool) (i : Fin p) (z : Cell) :
    BMove p s fx fy z∈Moved tiles s fx fy i ↔ z∈tiles i := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    have he' := BMove_inj p s fx fy he
    exact he' ▸ hx
  · intro h
    exact Finset.mem_image.mpr ⟨z,h,rfl⟩

/-- Every one of the four side-contact profiles is contiguous. -/
theorem all_side_interval {p : ℕ} (tiles : Fin p→Finset Cell)
    (ht : ∀ i, Connected (tiles i))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles)
    (i : Fin p) (normal high : Bool) (a b z : Cell)
    (ha : a∈tiles i) (hb' : b∈tiles i)
    (han : Coord normal a=Level p high)
    (hbn : Coord normal b=Level p high)
    (hzn : Coord normal z=Level p high) (hzB : Board p z)
    (hlo : Coord (!normal) a≤Coord (!normal) z)
    (hhi : Coord (!normal) z≤Coord (!normal) b) :
    z∈tiles i := by
  by_cases he : Coord (!normal) z=Coord (!normal) b
  · have hzb : z=b := by
      cases normal <;> simp [Coord] at * <;> exact Prod.ext (by omega) (by omega)
    exact hzb.symm ▸ hb'
  have hlt : Coord (!normal) z<Coord (!normal) b := by omega
  let s := !normal
  let f := BMove p s false high
  let tiles' := Moved tiles s false high
  have hx (w : Cell) : (f w).1=Coord (!normal) w := by
    cases normal <;> rfl
  have hy (w : Cell) (h : Coord normal w=Level p high) : (f w).2=0 := by
    have heq : (f w).2=Flip p high (Coord normal w) := by cases normal <;> rfl
    rw [heq,h,flip_level]
  have ha' : f a∈tiles' i := Finset.mem_image.mpr ⟨a,ha,rfl⟩
  have hb'' : f b∈tiles' i := Finset.mem_image.mpr ⟨b,hb',rfl⟩
  have hz' : f z=((f z).1,0) := Prod.ext rfl (hy z hzn)
  have hzB' : Board p ((f z).1,0) := by
    rw [← hz']
    exact (BMove_board p s false high z).mpr hzB
  have hm := bottom_gap_from_invariants tiles'
    (moved_connected tiles ht s false high) (moved_disjoint tiles hd s false high)
    (moved_cover tiles hb s false high) (moved_narrow tiles hn s false high)
    (moved_common tiles hc s false high) i (f a) (f b) ha' hb''
    (hy b hbn) (by rw [hx,hx]; omega) (Or.inl (hy a han)) ((f z).1)
    (by rw [hx,hx]; exact hlo) (by rw [hx,hx]; exact hlt) hzB'
  rw [← hz'] at hm
  exact (moved_mem_iff tiles s false high i z).mp hm

/-- Every pair of adjacent side contacts contains its physical corner. -/
theorem all_corner_contains {p : ℕ} (hp : 0<p) (tiles : Fin p→Finset Cell)
    (ht : ∀ i, Connected (tiles i))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles)
    (i : Fin p) (fx fy : Bool) (a b : Cell)
    (ha : a∈tiles i) (hb' : b∈tiles i)
    (hax : a.1=Level p fx) (hby : b.2=Level p fy) :
    (Level p fx,Level p fy)∈tiles i := by
  let f := BMove p false fx fy
  let tiles' := Moved tiles false fx fy
  let z : Cell := (Level p fx,Level p fy)
  have hz : f z=(0,0) := by
    apply Prod.ext <;> simp [f,z,BMove,Coord,flip_level]
  have ha0 : (f a).1=0 := by
    change Flip p fx a.1=0
    rw [hax,flip_level]
  have hb0 : (f b).2=0 := by
    change Flip p fy b.2=0
    rw [hby,flip_level]
  have ha' : f a∈tiles' i := Finset.mem_image.mpr ⟨a,ha,rfl⟩
  have hb'' : f b∈tiles' i := Finset.mem_image.mpr ⟨b,hb',rfl⟩
  by_cases hbx : (f b).1=0
  · have he : f b=(0,0) := Prod.ext hbx hb0
    have hzb : f z∈tiles' i := by rw [hz,← he]; exact hb''
    exact (moved_mem_iff tiles false fx fy i z).mp hzb
  have hB : Board p (f b) := (BMove_board p false fx fy b).mpr ((hb b).mp ⟨i,hb'⟩)
  have hm := bottom_gap_from_invariants tiles'
    (moved_connected tiles ht false fx fy) (moved_disjoint tiles hd false fx fy)
    (moved_cover tiles hb false fx fy) (moved_narrow tiles hn false fx fy)
    (moved_common tiles hc false fx fy) i (f a) (f b) ha' hb''
    hb0 (by rw [ha0]; have h := hB.1; omega) (Or.inr ha0) 0
    (by rw [ha0]) (by have h := hB.1; omega) (by unfold Board; dsimp; omega)
  rw [← hz] at hm
  exact (moved_mem_iff tiles false fx fy i z).mp hm

end GridCut


namespace GridCut

theorem straight_of_congruent {P T : Finset Cell} (hc : Congruent P T)
    (hP : Straight P) : Straight T := by
  obtain ⟨shift,sx,sy,swap,_,_,hm⟩ := hc
  rcases hP with ⟨c,hc⟩|⟨c,hc⟩
  · cases swap
    · refine Or.inl ⟨shift.1+sx*c,?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (hm z).mp hz
      simp [hc x hx]
    · refine Or.inr ⟨shift.2+sy*c,?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (hm z).mp hz
      simp [hc x hx]
  · cases swap
    · refine Or.inr ⟨shift.2+sy*c,?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (hm z).mp hz
      simp [hc x hx]
    · refine Or.inl ⟨shift.1+sx*c,?_⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (hm z).mp hz
      simp [hc x hx]

theorem nonstraight_all {p : ℕ} (tiles : Fin p→Finset Cell)
    (hc : ∀ i j,Congruent (tiles i) (tiles j))
    (hex : ∃ i,¬Straight (tiles i)) : ∀ j,¬Straight (tiles j) := by
  obtain ⟨i,hi⟩ := hex
  intro j hj
  exact hi (straight_of_congruent (hc j i) hj)

/-- The four-side interval property follows directly from original
prime-square assumptions on any hypothetical nonstraight tiling. -/
theorem all_side_interval_of_congruent {p : ℕ} (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∃ i,¬Straight (tiles i))
    (i : Fin p) (normal high : Bool) (a b z : Cell)
    (ha : a∈tiles i) (hb' : b∈tiles i)
    (han : Coord normal a=Level p high)
    (hbn : Coord normal b=Level p high)
    (hzn : Coord normal z=Level p high) (hzB : Board p z)
    (hlo : Coord (!normal) a≤Coord (!normal) z)
    (hhi : Coord (!normal) z≤Coord (!normal) b) :
    z∈tiles i :=
  all_side_interval tiles ht hd hb
    (narrow_of_nonstraight tiles hcard ht hb (nonstraight_all tiles hcong hns))
    (common_span_of_congruent tiles hcong) i normal high a b z ha hb' han hbn hzn hzB hlo hhi

/-- The adjacent-side corner property follows from actual tiling,
cardinality and congruence alone in the nonstraight case. -/
theorem all_corner_contains_of_congruent {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∃ i,¬Straight (tiles i))
    (i : Fin p) (fx fy : Bool) (a b : Cell)
    (ha : a∈tiles i) (hb' : b∈tiles i)
    (hax : a.1=Level p fx) (hby : b.2=Level p fy) :
    (Level p fx,Level p fy)∈tiles i :=
  all_corner_contains hp tiles ht hd hb
    (narrow_of_nonstraight tiles hcard ht hb (nonstraight_all tiles hcong hns))
    (common_span_of_congruent tiles hcong) i fx fy a b ha hb' hax hby

end GridCut


namespace GridCut

def Face (P : Finset Cell) (normal : Bool) (c : ℤ) : Finset Cell :=
  P.filter (fun z => Coord normal z=c)

def LineContiguous (P : Finset Cell) (normal : Bool) (c : ℤ) : Prop :=
  ∀ a∈P, ∀ b∈P, Coord normal a=c → Coord normal b=c →
    ∀ z, Coord normal z=c → Coord (!normal) a≤Coord (!normal) z →
      Coord (!normal) z≤Coord (!normal) b → z∈P

/-- Any bottom wall contact transports to a contiguous extreme face of the
prototype with exactly the same number of cells. -/
theorem bottom_face_correspondence {p : ℕ} (P T : Finset Cell)
    (hc : Congruent P T) (hboard : ∀ z∈T,Board p z)
    (hcont : LineContiguous T true 0) :
    ∃ v : Bool, ∃ c : ℤ,
      ((∀ x∈P,c≤Coord v x)∨(∀ x∈P,Coord v x≤c)) ∧
      (Face P v c).card=(Face T true 0).card ∧
      LineContiguous P v c := by
  classical
  obtain ⟨shift,sx,sy,swap,hx,hy,hm⟩ := hc
  let f : Cell→Cell := fun x =>
    let coords := if swap then (x.2,x.1) else x
    (shift.1+sx*coords.1,shift.2+sy*coords.2)
  let v := !swap
  let c := -sy*shift.2
  have hf : Function.Injective f := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> cases swap <;>
      simp [f,hx,hy] at h1 h2 <;> exact Prod.ext (by omega) (by omega)
  have hxf (z : Cell) : (f z).1=shift.1+sx*Coord (!v) z := by
    cases swap <;> rfl
  have hyf (z : Cell) : (f z).2=shift.2+sy*Coord v z := by
    cases swap <;> rfl
  have him (z : Cell) (hz : z∈P) : f z∈T :=
    (hm (f z)).mpr ⟨z,hz,rfl⟩
  have hiff (z : Cell) : (f z).2=0 ↔ Coord v z=c := by
    rw [hyf]
    rcases hy with hy|hy <;> simp [c,hy] <;> omega
  have hext : (∀ x∈P,c≤Coord v x)∨(∀ x∈P,Coord v x≤c) := by
    rcases hy with h|h
    · left
      intro z hz
      have hB := (hboard (f z) (him z hz)).2.2.1
      rw [hyf,h] at hB
      simp [c,h] at *
      omega
    · right
      intro z hz
      have hB := (hboard (f z) (him z hz)).2.2.1
      rw [hyf,h] at hB
      simp [c,h] at *
      omega
  have heq : (Face P v c).image f = Face T true 0 := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hz
      have h := Finset.mem_filter.mp hx'
      exact Finset.mem_filter.mpr ⟨him x h.1,(hiff x).mpr h.2⟩
    · intro hz
      have h := Finset.mem_filter.mp hz
      obtain ⟨x,hx',he⟩ := (hm z).mp h.1
      have h' : z=f x := he
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨hx',(hiff x).mp (h' ▸ h.2)⟩,h'.symm⟩
  refine ⟨v,c,hext,?_,?_⟩
  · rw [← heq,Finset.card_image_of_injective _ hf]
  · intro a ha b hb han hbn z hzn hlo hhi
    have ha' := him a ha
    have hb' := him b hb
    have han' := (hiff a).mpr han
    have hbn' := (hiff b).mpr hbn
    have hzn' := (hiff z).mpr hzn
    have ht : f z∈T := by
      rcases hx with hx|hx
      · apply hcont (f a) ha' (f b) hb' han' hbn' (f z) hzn'
        · change (f a).1≤(f z).1
          rw [hxf,hxf,hx]
          omega
        · change (f z).1≤(f b).1
          rw [hxf,hxf,hx]
          omega
      · apply hcont (f b) hb' (f a) ha' hbn' han' (f z) hzn'
        · change (f b).1≤(f z).1
          rw [hxf,hxf,hx]
          omega
        · change (f z).1≤(f a).1
          rw [hxf,hxf,hx]
          omega
    obtain ⟨w,hw,he⟩ := (hm (f z)).mp ht
    have he' : f z=f w := he
    exact (hf he').symm ▸ hw

theorem bottom_contiguous_of_congruent {p : ℕ} (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i : Fin p) :
    LineContiguous (tiles i) true 0 := by
  intro a ha b hb' han hbn z hzn hlo hhi
  have hBa := (hb a).mp ⟨i,ha⟩
  have hBb := (hb b).mp ⟨i,hb'⟩
  have hBz : Board p z := by
    change z.2=0 at hzn
    change a.1≤z.1 at hlo
    change z.1≤b.1 at hhi
    unfold Board at *
    omega
  exact all_side_interval_of_congruent tiles hcard ht hcong hd hb hns i true false
    a b z ha hb' han hbn hzn hBz hlo hhi

theorem prototype_bottom_face {p : ℕ} (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i j : Fin p) :
    ∃ v : Bool, ∃ c : ℤ,
      ((∀ x∈tiles j,c≤Coord v x)∨(∀ x∈tiles j,Coord v x≤c)) ∧
      (Face (tiles j) v c).card=(Face (tiles i) true 0).card ∧
      LineContiguous (tiles j) v c :=
  bottom_face_correspondence (tiles j) (tiles i) (hcong j i)
    (fun z hz => (hb z).mp ⟨i,hz⟩) (bottom_contiguous_of_congruent tiles hcard ht hcong hd hb hns i)

end GridCut


open scoped BigOperators
namespace GridCut

/-- Bottom contacts partition the p bottom-wall cells exactly. -/
theorem bottom_face_sum {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z) :
    ∑ i : Fin p, (Face (tiles i) true 0).card = p := by
  classical
  let f : Fin p→Cell := fun x => ((x.val:ℤ),0)
  let B : Finset Cell := Finset.univ.image f
  let R : Fin p→Finset Cell := fun i => Face (tiles i) true 0
  have hfi : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have h := congrArg Prod.fst hab
    change (a.val:ℤ)=(b.val:ℤ) at h
    exact_mod_cast h
  have hBc : B.card=p := by
    change (Finset.univ.image f).card=p
    rw [Finset.card_image_of_injective _ hfi]
    simp
  have hBd : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint R := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.disjoint_left.mp (hd i j hij))
      (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz').1
  have hU : (Finset.univ : Finset (Fin p)).biUnion R=B := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
      have hm : z∈tiles i ∧ z.2=0 := Finset.mem_filter.mp hi
      have hB := (hb z).mp ⟨i,hm.1⟩
      have hidx : z.1.toNat<p := by unfold Board at hB; omega
      apply Finset.mem_image.mpr
      refine ⟨⟨z.1.toNat,hidx⟩,Finset.mem_univ _,?_⟩
      apply Prod.ext
      · change (z.1.toNat:ℤ)=z.1
        unfold Board at hB
        omega
      · exact hm.2.symm
    · intro hz
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hz
      have hboard : Board p (f x) := by
        dsimp [Board,f]
        have hxl := x.isLt
        omega
      obtain ⟨i,hi⟩ := (hb (f x)).mpr hboard
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      rw [← hx]
      exact Finset.mem_filter.mpr ⟨hi,rfl⟩
  calc
    (∑ i : Fin p, (Face (tiles i) true 0).card) =
      ((Finset.univ : Finset (Fin p)).biUnion R).card :=
        (Finset.card_biUnion hBd).symm
    _=p := by rw [hU,hBc]

theorem sum_mod_two_zero {α : Type*} [DecidableEq α] (S : Finset α) (f : α→ℕ)
    (h : ∀ i∈S,(f i)%2=0) : (∑ i∈S,f i)%2=0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    omega

/-- Every prototype of a nonstraight congruent tiling of an odd square
has a nonempty odd-cardinality contiguous extreme face. -/
theorem odd_contiguous_extreme_face {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,Connected (tiles i))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i) ↔ Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (j : Fin p) :
    ∃ v : Bool, ∃ c : ℤ,
      ((∀ x∈tiles j,c≤Coord v x)∨(∀ x∈tiles j,Coord v x≤c)) ∧
      (Face (tiles j) v c).card%2=1 ∧ LineContiguous (tiles j) v c := by
  have hi : ∃ i : Fin p, (Face (tiles i) true 0).card%2=1 := by
    by_contra! hn
    have hmod := sum_mod_two_zero (Finset.univ : Finset (Fin p))
      (fun i => (Face (tiles i) true 0).card) (by intro i _; have h := hn i; omega)
    rw [bottom_face_sum hp tiles hd hb,ho] at hmod
    omega
  obtain ⟨i,hi⟩ := hi
  obtain ⟨v,c,he,hc,hcont⟩ := prototype_bottom_face tiles hcard ht hcong hd hb hns i j
  exact ⟨v,c,he,by rw [hc]; exact hi,hcont⟩

end GridCut


-- Complete GridCut topology, all walls, exact extreme face transport, and
-- odd contiguous extreme face necessity. Strict pinned Lean4.33.1 direct
-- stdin exit0; standard axioms only.

namespace PrimeCheckerboardMembership

def chi (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1

def scoreCell (z : ℤ × ℤ) : ℤ :=
  chi z.1 + chi z.2 + chi z.1 * chi z.2

def scoreTile (S : Finset (ℤ × ℤ)) : ℤ := ∑ z ∈ S, scoreCell z

theorem chi_range (p : ℕ) :
    ∑ a ∈ Finset.range p, chi (a:ℤ) = (p%2:ℕ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    unfold chi
    split_ifs <;> omega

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

theorem board_score (p : ℕ) (hp : p%2=1) :
    scoreTile (board p) = 2*(p:ℤ)+1 := by
  classical
  have hχ : ∑ a ∈ Finset.range p, chi (a:ℤ) = 1 := by
    rw [chi_range, hp]
    norm_num
  unfold scoreTile board
  rw [Finset.sum_image (fun x _ y _ h => toCellInj h)]
  change (∑ x ∈ (Finset.range p) ×ˢ (Finset.range p), scoreCell (toCell x)) = _
  rw [Finset.sum_product]
  simp only [scoreCell, toCell, Finset.sum_add_distrib]
  have hm : (∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
      chi (x:ℤ) * chi (y:ℤ)) = 1 := by
    simp_rw [← Finset.mul_sum, hχ, mul_one]
    exact hχ
  rw [hm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hχ, mul_one]
  rw [← Finset.mul_sum, hχ]
  omega

theorem score_sum_of_tiling
    {p : ℕ} (hp : p%2=1)
    (tiles : Fin p → Finset (ℤ × ℤ))
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z : ℤ × ℤ, (∃ i, z ∈ tiles i) ↔
      0 ≤ z.1 ∧ z.1 < (p:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p:ℤ)) :
    ∑ i : Fin p, scoreTile (tiles i) = 2*(p:ℤ)+1 := by
  classical
  have hdisj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint tiles := by
    intro i _ j _ hij
    exact hd i j hij
  have hu : (Finset.univ : Finset (Fin p)).biUnion tiles = board p := by
    ext z
    rw [board_mem, ← hb]
    constructor
    · intro hz
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
      exact ⟨i,hi⟩
    · intro hz
      obtain ⟨i,hi⟩ := hz
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  unfold scoreTile
  rw [← Finset.sum_biUnion hdisj, hu]
  exact board_score p hp

end PrimeCheckerboardMembership


namespace PrimeCheckerboardMembership

theorem chi_cases (x : ℤ) : chi x = 1 ∨ chi x = -1 := by
  unfold chi
  split_ifs <;> simp

theorem chi_add (x y : ℤ) : chi (x+y) = chi x * chi y := by
  unfold chi
  split_ifs <;> norm_num at * <;> omega

theorem chi_neg (x : ℤ) : chi (-x) = chi x := by
  unfold chi
  split_ifs <;> omega

theorem chi_sign (s x : ℤ) (hs : s=1 ∨ s= -1) : chi (s*x) = chi x := by
  rcases hs with h|h
  · simp [h]
  · simp [h, chi_neg]

def axX (P : Finset (ℤ×ℤ)) : ℤ := ∑ z∈P, chi z.1
def axY (P : Finset (ℤ×ℤ)) : ℤ := ∑ z∈P, chi z.2
def axXY (P : Finset (ℤ×ℤ)) : ℤ := ∑ z∈P, chi z.1 * chi z.2

def move (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool) (z : ℤ×ℤ) : ℤ×ℤ :=
  (shift.1 + sx * (if swap then z.2 else z.1),
    shift.2 + sy * (if swap then z.1 else z.2))

theorem move_injective (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool)
    (hx : sx=1 ∨ sx= -1) (hy : sy=1 ∨ sy= -1) :
    Function.Injective (move shift sx sy swap) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    cases swap <;> simp [move,hx,hy] at h1 h2 <;>
      exact Prod.ext (by omega) (by omega)

theorem score_move
    (P T : Finset (ℤ×ℤ)) (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool)
    (hx : sx=1 ∨ sx= -1) (hy : sy=1 ∨ sy= -1)
    (hm : ∀ z, z∈T ↔ ∃ x∈P, z=move shift sx sy swap x) :
    scoreTile T =
      chi (if swap then shift.2 else shift.1) * axX P +
      chi (if swap then shift.1 else shift.2) * axY P +
      chi shift.1 * chi shift.2 * axXY P := by
  classical
  have hI : P.image (move shift sx sy swap) = T := by
    ext z
    rw [hm]
    constructor
    · intro hz
      obtain ⟨x,hx',h⟩ := Finset.mem_image.mp hz
      exact ⟨x,hx',h.symm⟩
    · intro hz
      obtain ⟨x,hx',h⟩ := hz
      exact Finset.mem_image.mpr ⟨x,hx',h.symm⟩
  unfold scoreTile
  rw [← hI, Finset.sum_image (fun x _ y _ h => move_injective shift sx sy swap hx hy h)]
  cases swap <;> simp only [scoreCell, move, Bool.false_eq_true, if_false,
    if_true, chi_add, chi_sign sx _ hx, chi_sign sy _ hy, axX,axY,axXY]
  all_goals
    simp only [Finset.sum_add_distrib]
  · have hprod : (∑ z∈P, (chi shift.1 * chi z.1) * (chi shift.2 * chi z.2)) =
        chi shift.1 * chi shift.2 * (∑ z∈P, chi z.1 * chi z.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [hprod, ← Finset.mul_sum, ← Finset.mul_sum]
  · have hprod : (∑ z∈P, (chi shift.1 * chi z.2) * (chi shift.2 * chi z.1)) =
        chi shift.1 * chi shift.2 * (∑ z∈P, chi z.1 * chi z.2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [hprod, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

theorem score_family_move
    (P T : Finset (ℤ×ℤ)) (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool)
    (hx : sx=1 ∨ sx= -1) (hy : sy=1 ∨ sy= -1)
    (hm : ∀ z, z∈T ↔ ∃ x∈P, z=move shift sx sy swap x)
    (hX : axX P = -1) (hY : axY P = -3) (hZ : axXY P = -1) :
    scoreTile T ≤ 3 := by
  rw [score_move P T shift sx sy swap hx hy hm,hX,hY,hZ]
  rcases chi_cases shift.1 with h1|h1 <;> rcases chi_cases shift.2 with h2|h2 <;>
    cases swap <;> norm_num [h1,h2]

theorem score_family_bottom_move
    (P T : Finset (ℤ×ℤ)) (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool)
    (hx : sx=1 ∨ sx= -1) (hy : sy=1 ∨ sy= -1)
    (hm : ∀ z, z∈T ↔ ∃ x∈P, z=move shift sx sy swap x)
    (hX : axX P = -1) (hY : axY P = -3) (hZ : axXY P = -1)
    (hn : (if swap then shift.1 else shift.2)%2=0) :
    scoreTile T ≤ -1 := by
  rw [score_move P T shift sx sy swap hx hy hm,hX,hY,hZ]
  cases swap
  · simp at hn
    have h2 : chi shift.2=1 := by simp [chi,hn]
    rcases chi_cases shift.1 with h1|h1 <;> norm_num [h1,h2]
  · simp at hn
    have h1 : chi shift.1=1 := by simp [chi,hn]
    rcases chi_cases shift.2 with h2|h2 <;> norm_num [h1,h2]

end PrimeCheckerboardMembership

namespace PrimeBoundaryCheckerboard

/-- Exact numerical core: at least p-4 of the p tiles have score at most -1,
all tiles at most 3, but their total is 2p+1. -/
theorem score_obstruction
    {p : ℕ} (hp : 6 ≤ p)
    (good : Finset (Fin p)) (score : Fin p → ℤ)
    (hperim : 4*(p:ℤ) ≤ 4*(good.card:ℤ) +
      2*((p:ℤ)+4-(good.card:ℤ)))
    (hgood : ∀ i ∈ good, score i ≤ -1)
    (hall : ∀ i, score i ≤ 3)
    (hsum : ∑ i : Fin p, score i = 2*(p:ℤ)+1) : False := by
  classical
  let ind : Fin p → ℤ := fun i => if i ∈ good then 1 else 0
  have hi : (∑ i : Fin p, ind i) = (good.card:ℤ) := by
    have hf : (Finset.univ : Finset (Fin p)).filter (fun i => i ∈ good) = good := by
      ext i
      simp
    change (∑ i : Fin p, if i ∈ good then (1:ℤ) else 0) = _
    rw [← Finset.sum_filter, hf]
    simp
  have hle : (∑ i : Fin p, score i) ≤ ∑ i : Fin p, (3-4*ind i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i ∈ good
    · simpa [ind, h] using hgood i h
    · simpa [ind, h] using hall i
  have heq : (∑ i : Fin p, (3-4*ind i)) = 3*(p:ℤ)-4*(good.card:ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hi]
    simp [mul_comm]
  rw [heq, hsum] at hle
  omega

/-- Per-tile contact bridge, based only on count of its occupied sides and
length sum over these sides. Every length-four tile has at most one such
side; any other contact length is at most two. -/
theorem score_obstruction_from_counts
    {p : ℕ} (hp : 6 ≤ p)
    (good : Finset (Fin p)) (score : Fin p → ℤ)
    (touch len : Fin p → ℕ)
    (hperim : ∑ i : Fin p, len i = 4*p)
    (htouch : ∑ i : Fin p, touch i ≤ p+4)
    (hlen : ∀ i : Fin p, (len i:ℤ) ≤ 2*(touch i:ℤ)+
      2*(if i∈good then (1:ℤ) else 0))
    (hgood : ∀ i∈good, score i ≤ -1)
    (hall : ∀ i, score i ≤ 3)
    (hsum : ∑ i : Fin p, score i = 2*(p:ℤ)+1) : False := by
  classical
  have hi : (∑ i : Fin p, if i ∈ good then (1:ℤ) else 0) =
      (good.card:ℤ) := by
    have hf : (Finset.univ : Finset (Fin p)).filter (fun i => i ∈ good) = good := by
      ext i
      simp
    rw [← Finset.sum_filter, hf]
    simp
  have hsumlen : (∑ i : Fin p, (len i:ℤ)) ≤
      ∑ i : Fin p, (2*(touch i:ℤ)+2*(if i∈good then (1:ℤ) else 0)) :=
    Finset.sum_le_sum (fun i _ => hlen i)
  have hL : (∑ i : Fin p, (len i:ℤ)) = 4*(p:ℤ) := by
    exact_mod_cast hperim
  have hT : (∑ i : Fin p, (touch i:ℤ)) ≤ (p:ℤ)+4 := by
    exact_mod_cast htouch
  rw [hL, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hi] at hsumlen
  apply score_obstruction hp good score _ hgood hall hsum
  omega

/-- Local phase calculation for any D4 placement of the explicit prototype.
The local y phase is +1 whenever the unique length-four face is exposed. -/
theorem phase_bound (sx sy : ℤ)
    (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1) :
    -sx - 3*sy - sx*sy ≤ 3 := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [hx,hy]

theorem phase_good (sx : ℤ) (hx : sx = 1 ∨ sx = -1) :
    -sx - 3*1 - sx*1 ≤ -1 := by
  rcases hx with hx|hx <;> simp [hx]

end PrimeBoundaryCheckerboard


namespace PrimeBoundaryCheckerboard

/-- Exact contact count for any finite board side set, via disjoint coverage. -/
theorem wall_card_partition {α : Type*} [DecidableEq α] {p : ℕ}
    (tiles : Fin p → Finset α) (W : Finset α)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hc : ∀ z∈W, ∃ i, z∈tiles i) :
    ∑ i : Fin p, (tiles i ∩ W).card = W.card := by
  classical
  let R : Fin p → Finset α := fun i => tiles i ∩ W
  have hdisj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint R := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    exact (Finset.disjoint_left.mp (hd i j hij))
      (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hj).1
  have hu : (Finset.univ : Finset (Fin p)).biUnion R = W := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_inter.mp hi).2
    · intro hz
      obtain ⟨i,hi⟩ := hc z hz
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hi,hz⟩⟩
  calc
    _ = ((Finset.univ : Finset (Fin p)).biUnion R).card :=
      (Finset.card_biUnion hdisj).symm
    _ = _ := congrArg Finset.card hu

theorem four_wall_perimeter {α : Type*} [DecidableEq α] {p : ℕ}
    (tiles : Fin p → Finset α) (walls : Fin 4 → Finset α)
    (hd : ∀ i j, i ≠ j → Disjoint (tiles i) (tiles j))
    (hc : ∀ s z, z∈walls s → ∃ i, z∈tiles i)
    (hw : ∀ s, (walls s).card = p) :
    ∑ i : Fin p, ∑ s : Fin 4, (tiles i ∩ walls s).card = 4*p := by
  rw [Finset.sum_comm]
  simp_rw [wall_card_partition tiles _ hd (hc _), hw]
  simp

def touchCount (len : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter (fun s => 0 < len s)).card

def longCount (len : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter (fun s => len s = 4)).card

theorem indicator_count {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ i : α, if P i then (1:ℕ) else 0) =
      (Finset.univ.filter P).card := by
  rw [← Finset.sum_filter]
  simp

theorem local_contact_budget (len : Fin 4 → ℕ)
    (h : ∀ s, len s ≤ 2 ∨ len s = 4) :
    ∑ s : Fin 4, len s ≤ 2*touchCount len + 2*longCount len := by
  have hs : ∀ s : Fin 4, len s ≤
      2*(if 0 < len s then 1 else 0) + 2*(if len s=4 then 1 else 0) := by
    intro s
    rcases h s with h|h <;> split_ifs <;> omega
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun s _ => hs s)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, indicator_count,
    touchCount, longCount] using ht

/-- Finite contact bookkeeping and parity score completely combined.
Geometric content remains in the four incidence hypotheses. -/
theorem four_side_score_obstruction {p : ℕ} (hp : 6 ≤ p)
    (len : Fin p → Fin 4 → ℕ) (score : Fin p → ℤ)
    (hperim : ∑ i : Fin p, ∑ s : Fin 4, len i s = 4*p)
    (hprofile : ∀ i s, len i s ≤ 2 ∨ len i s = 4)
    (hlong : ∀ i, longCount (len i) ≤ 1)
    (htouch : ∀ i, touchCount (len i) ≤ 2)
    (hcorner : ((Finset.univ : Finset (Fin p)).filter
      (fun i => touchCount (len i)=2)).card ≤ 4)
    (hgood : ∀ i, longCount (len i)=1 → score i ≤ -1)
    (hall : ∀ i, score i ≤ 3)
    (hsum : ∑ i : Fin p, score i = 2*(p:ℤ)+1) : False := by
  classical
  let good : Finset (Fin p) := Finset.univ.filter (fun i => longCount (len i)=1)
  have hg : ∀ i, (if i ∈ good then (1:ℕ) else 0) = longCount (len i) := by
    intro i
    have hm := hlong i
    by_cases h : longCount (len i)=1
    · simp [good,h]
    · simp [good,h]
      omega
  have ht : (∑ i : Fin p, touchCount (len i)) ≤ p+4 := by
    have hpoint : ∀ i : Fin p, touchCount (len i) ≤
        1+(if touchCount (len i)=2 then (1:ℕ) else 0) := by
      intro i
      have hb := htouch i
      split_ifs <;> omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun i _ => hpoint i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, indicator_count] at hsum
    norm_num at hsum
    omega
  apply score_obstruction_from_counts hp good score (fun i => touchCount (len i))
    (fun i => ∑ s : Fin 4, len i s) hperim ht _ _ hall hsum
  · intro i
    have h := local_contact_budget (len i) (hprofile i)
    rw [← hg i] at h
    exact_mod_cast h
  · intro i hi
    exact hgood i (Finset.mem_filter.mp hi).2

end PrimeBoundaryCheckerboard


namespace PrimeBoundaryCheckerboard
open PrimeCheckerboardMembership (scoreTile)

def wallPoint (p : ℕ) (s : Fin 4) (x : Fin p) : ℤ×ℤ :=
  if s.val=0 then ((x.val:ℤ),0)
  else if s.val=1 then ((x.val:ℤ),(p:ℤ)-1)
  else if s.val=2 then (0,(x.val:ℤ))
  else ((p:ℤ)-1,(x.val:ℤ))

def wall (p : ℕ) (s : Fin 4) : Finset (ℤ×ℤ) :=
  Finset.univ.image (wallPoint p s)

theorem wallPoint_inj (p : ℕ) (s : Fin 4) : Function.Injective (wallPoint p s) := by
  intro a b h
  apply Fin.ext
  unfold wallPoint at h
  split_ifs at h <;> simp_all

theorem wall_card (p : ℕ) (s : Fin 4) : (wall p s).card=p := by
  unfold wall
  rw [Finset.card_image_of_injective _ (wallPoint_inj p s)]
  simp

theorem wall_inside (p : ℕ) (hp : 0<p) (s : Fin 4) (z : ℤ×ℤ)
    (hz : z∈wall p s) :
    0 ≤ z.1 ∧ z.1 < (p:ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p:ℤ) := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
  have hx := x.isLt
  unfold wallPoint
  split_ifs <;> dsimp <;> omega

def wallLen {p : ℕ} (tiles : Fin p → Finset (ℤ×ℤ)) (i : Fin p) (s : Fin 4) : ℕ :=
  (tiles i ∩ wall p s).card

/-- Fully concrete board-level exclusion, with only local geometric
incidence and phase-score premises. Compatible with OMA's Cell and
coverage/disjointness statements. -/
theorem board_score_obstruction {p : ℕ} (hp : 6≤p) (ho : p%2=1)
    (tiles : Fin p → Finset (ℤ×ℤ))
    (hd : ∀ i j, i≠j → Disjoint (tiles i) (tiles j))
    (hb : ∀ z : ℤ×ℤ, (∃ i, z∈tiles i) ↔
      0≤z.1 ∧ z.1<(p:ℤ) ∧ 0≤z.2 ∧ z.2<(p:ℤ))
    (hprofile : ∀ i s, wallLen tiles i s≤2 ∨ wallLen tiles i s=4)
    (hlong : ∀ i, longCount (wallLen tiles i)≤1)
    (htouch : ∀ i, touchCount (wallLen tiles i)≤2)
    (hcorner : ((Finset.univ : Finset (Fin p)).filter
      (fun i => touchCount (wallLen tiles i)=2)).card≤4)
    (hgood : ∀ i, longCount (wallLen tiles i)=1 → scoreTile (tiles i)≤ -1)
    (hall : ∀ i, scoreTile (tiles i)≤3) : False := by
  apply four_side_score_obstruction hp (wallLen tiles) (fun i => scoreTile (tiles i))
    _ hprofile hlong htouch hcorner hgood hall _
  · exact four_wall_perimeter tiles (wall p) hd
      (fun s z hz => (hb z).mpr (wall_inside p (by omega) s z hz)) (wall_card p)
  · exact PrimeCheckerboardMembership.score_sum_of_tiling ho tiles hd hb

end PrimeBoundaryCheckerboard


-- Combined actual board, wall, count, D4 transport and score obstruction
-- verified 2026-12-24 05:15 UTC under pinned Lean4.33.1, Mathlib,
-- -DwarningAsError=true, direct stdin exit 0; standard axioms only.


-- Append after verified GridCut four-wall transport and verified
-- PrimeBoundaryCheckerboard.board_score_obstruction source.
namespace GridCut
open PrimeBoundaryCheckerboard (wall wallPoint wall_inside wallLen touchCount)

def sideIndex (normal high : Bool) : Fin 4 :=
  if normal then (if high then 1 else 0) else (if high then 3 else 2)

theorem wallPoint_normal (p : ℕ) (normal high : Bool) (x : Fin p) :
    Coord normal (wallPoint p (sideIndex normal high) x)=Level p high := by
  cases normal <;> cases high <;> rfl

theorem wallPoint_tangent (p : ℕ) (normal high : Bool) (x : Fin p) :
    Coord (!normal) (wallPoint p (sideIndex normal high) x)=(x.val:ℤ) := by
  cases normal <;> cases high <;> rfl

theorem wall_member_iff (p : ℕ) (hp : 0<p) (normal high : Bool) (z : Cell) :
    z∈wall p (sideIndex normal high) ↔
      Board p z ∧ Coord normal z=Level p high := by
  constructor
  · intro hz
    have hB := wall_inside p hp (sideIndex normal high) z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hB,wallPoint_normal p normal high x⟩
  · intro hz
    have hk := board_coord hz.1 (!normal)
    let x : Fin p := ⟨(Coord (!normal) z).toNat,by omega⟩
    have ht : (x.val:ℤ)=Coord (!normal) z := by dsimp [x]; omega
    have hn := wallPoint_normal p normal high x
    have ht' := wallPoint_tangent p normal high x
    apply Finset.mem_image.mpr
    refine ⟨x,Finset.mem_univ _,?_⟩
    have he : Coord normal (wallPoint p (sideIndex normal high) x)=Coord normal z :=
      hn.trans hz.2.symm
    have he' : Coord (!normal) (wallPoint p (sideIndex normal high) x)=Coord (!normal) z :=
      ht'.trans ht
    cases normal
    · exact Prod.ext he he'
    · exact Prod.ext he' he

def touchSet {p : ℕ} (tiles : Fin p→Finset Cell) (i : Fin p) : Finset (Fin 4) :=
  Finset.univ.filter (fun s => 0<wallLen tiles i s)

theorem touch_iff {p : ℕ} (hp : 0<p) (tiles : Fin p→Finset Cell)
    (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z)
    (i : Fin p) (normal high : Bool) :
    sideIndex normal high∈touchSet tiles i ↔
      ∃ z∈tiles i, Coord normal z=Level p high := by
  constructor
  · intro h
    have hn : 0<(tiles i∩wall p (sideIndex normal high)).card :=
      (Finset.mem_filter.mp h).2
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hn
    have h1 := (Finset.mem_inter.mp hz).1
    have h2 := (Finset.mem_inter.mp hz).2
    exact ⟨z,h1,(wall_member_iff p hp normal high z).mp h2 |>.2⟩
  · intro h
    obtain ⟨z,hz,hn⟩ := h
    have hB := (hb z).mp ⟨i,hz⟩
    have hw := (wall_member_iff p hp normal high z).mpr ⟨hB,hn⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.card_pos.mpr ⟨z,Finset.mem_inter.mpr ⟨hz,hw⟩⟩⟩

theorem no_opposite_contacts {p : ℕ} (hp : 0<p) (tiles : Fin p→Finset Cell)
    (hn : Narrow tiles) (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z)
    (i : Fin p) (normal : Bool) :
    ¬(sideIndex normal false∈touchSet tiles i ∧
      sideIndex normal true∈touchSet tiles i) := by
  intro h
  obtain ⟨a,ha,ha'⟩ := (touch_iff hp tiles hb i normal false).mp h.1
  obtain ⟨b,hb',hb''⟩ := (touch_iff hp tiles hb i normal true).mp h.2
  have hspan := hn i b hb' a ha
  cases normal
  · change a.1=0 at ha'
    change b.1=(p:ℤ)-1 at hb''
    have he := hspan.1
    rw [hb'',ha',sub_zero,abs_of_nonneg (by omega)] at he
    omega
  · change a.2=0 at ha'
    change b.2=(p:ℤ)-1 at hb''
    have he := hspan.2
    rw [hb'',ha',sub_zero,abs_of_nonneg (by omega)] at he
    omega

theorem four_side_count :
    ∀ S : Finset (Fin 4),
      ¬(sideIndex false false∈S ∧ sideIndex false true∈S) →
      ¬(sideIndex true false∈S ∧ sideIndex true true∈S) →
      S.card≤2 ∧ (S.card=2→∃ fx fy : Bool,
        sideIndex false fx∈S ∧ sideIndex true fy∈S) := by
  intro S h23 h01
  change ¬((2:Fin 4)∈S ∧ (3:Fin 4)∈S) at h23
  change ¬((0:Fin 4)∈S ∧ (1:Fin 4)∈S) at h01
  have hU : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  have hf : Finset.univ.filter (fun i : Fin 4 => i∈S) = S := by ext i; simp
  have hsum := (PrimeBoundaryCheckerboard.indicator_count (fun i : Fin 4 => i∈S)).symm
  rw [hf, hU] at hsum
  have h0n : (0:Fin 4)∉({1,2,3}:Finset (Fin 4)) := by decide
  have h1n : (1:Fin 4)∉({2,3}:Finset (Fin 4)) := by decide
  have h2n : (2:Fin 4)∉({3}:Finset (Fin 4)) := by decide
  simp only [Finset.sum_insert h0n, Finset.sum_insert h1n, Finset.sum_insert h2n,
    Finset.sum_singleton] at hsum
  by_cases h0 : (0:Fin 4)∈S <;> by_cases h1 : (1:Fin 4)∈S <;>
    by_cases h2 : (2:Fin 4)∈S <;> by_cases h3 : (3:Fin 4)∈S <;>
    simp_all [sideIndex, Bool.exists_bool]

/-- Fully automatic incidence hypotheses for nonbar congruent tilings,
from the discrete quadrant-cut theorem. -/
theorem automatic_incidence {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (ht : ∀ i, Connected (tiles i))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles) :
    (∀ i,touchCount (wallLen tiles i)≤2) ∧
    ((Finset.univ : Finset (Fin p)).filter
      (fun i => touchCount (wallLen tiles i)=2)).card≤4 := by
  classical
  have hs (i : Fin p) := four_side_count (touchSet tiles i)
    (no_opposite_contacts hp tiles hn hb i false)
    (no_opposite_contacts hp tiles hn hb i true)
  refine ⟨fun i => (hs i).1,?_⟩
  let D : Finset (Fin p) := Finset.univ.filter (fun i => touchCount (wallLen tiles i)=2)
  have hw : ∀ i∈D, ∃ c : Bool×Bool, (Level p c.1,Level p c.2)∈tiles i := by
    intro i hi
    have hcount : (touchSet tiles i).card=2 := (Finset.mem_filter.mp hi).2
    obtain ⟨fx,fy,hx,hy⟩ := (hs i).2 hcount
    obtain ⟨a,ha,ha'⟩ := (touch_iff hp tiles hb i false fx).mp hx
    obtain ⟨b,hb',hb''⟩ := (touch_iff hp tiles hb i true fy).mp hy
    exact ⟨(fx,fy),all_corner_contains hp tiles ht hd hb hn hc i fx fy a b ha hb' ha' hb''⟩
  let f : ↥D→Bool×Bool := fun x => Classical.choose (hw x.val x.property)
  have hinj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    by_contra hn'
    have ha : (Level p (f a).1,Level p (f a).2)∈tiles a.val :=
      Classical.choose_spec (hw a.val a.property)
    have hb' : (Level p (f b).1,Level p (f b).2)∈tiles b.val :=
      Classical.choose_spec (hw b.val b.property)
    rw [he] at ha
    exact (Finset.disjoint_left.mp (hd a.val b.val hn')) ha hb'
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe] at hcard
  simpa [D] using hcard

end GridCut


-- Draft, not replayed yet. Intended appended after verified GridCut and checkerboard board source.


open scoped BigOperators
namespace PrimePhaseEnvelope

/-- The three parity sums force at most one quarter of the tiles to have
positive local y phase when the prototype's axial imbalances are -1,-3 and
its checkerboard imbalance is -1. Swap orientations do not affect the axial
SUM. This is the numerical core, independent of geometric transport. -/
theorem phase_count {p : ℕ} (sx sy : Fin p → ℤ)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1)
    (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (haxial : ∑ i : Fin p, (-sx i - 3 * sy i) = 2 * (p : ℤ))
    (hcross : ∑ i : Fin p, sx i * sy i = -1) :
    4 * (∑ i : Fin p, if sy i = 1 then (1 : ℤ) else 0) ≤ (p : ℤ) - 1 := by
  have hp (i : Fin p) :
      4 * (if sy i = 1 then (1 : ℤ) else 0) ≤
        3 - (-sx i - 3 * sy i) + sx i * sy i := by
    rcases hx i with h1|h1 <;> rcases hy i with h2|h2 <;> norm_num [h1,h2]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun i _ => hp i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      haxial, hcross] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith

/-- Phase-sensitive boundary length envelope, with geometry abstracted into
local contact bounds and a total corner bonus at most four times a constant.
Each eligible long face contributes at most ell-s extra contact; all others
at most s. The boundary total 4p therefore forces the displayed inequality. -/
theorem weighted_phase_envelope {p : ℕ}
    (sx sy len bonus : Fin p → ℤ) (s ell K : ℤ)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1)
    (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (haxial : ∑ i : Fin p, (-sx i - 3 * sy i) = 2 * (p : ℤ))
    (hcross : ∑ i : Fin p, sx i * sy i = -1)
    (hle : s ≤ ell)
    (hlen : ∀ i, len i ≤ s + (ell-s) * (if sy i=1 then (1:ℤ) else 0) + bonus i)
    (hbonus : ∑ i : Fin p, bonus i ≤ 4*K)
    (hperim : ∑ i : Fin p, len i = 4*(p:ℤ)) :
    (16-3*s-ell)*(p:ℤ) + (ell-s) ≤ 16*K := by
  let g : ℤ := ∑ i : Fin p, if sy i=1 then (1:ℤ) else 0
  have hg : 4*g ≤ (p:ℤ)-1 := phase_count sx sy hx hy haxial hcross
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun i _ => hlen i)
  rw [hperim, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  change 4*(p:ℤ) ≤ (p:ℤ)*s + (ell-s)*g + ∑ i : Fin p, bonus i at ht
  have hm := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hle)
  nlinarith

/-- If 3s+ell<16, the coefficient of p is a positive integer. This gives
a uniform finite cutoff whenever all four corner bonuses are bounded. -/
theorem finite_cutoff {p : ℕ}
    (sx sy len bonus : Fin p → ℤ) (s ell K : ℤ)
    (hx : ∀ i, sx i = 1 ∨ sx i = -1)
    (hy : ∀ i, sy i = 1 ∨ sy i = -1)
    (haxial : ∑ i : Fin p, (-sx i - 3 * sy i) = 2 * (p : ℤ))
    (hcross : ∑ i : Fin p, sx i * sy i = -1)
    (hle : s ≤ ell) (hsmall : 3*s+ell < 16)
    (hlen : ∀ i, len i ≤ s + (ell-s) * (if sy i=1 then (1:ℤ) else 0) + bonus i)
    (hbonus : ∑ i : Fin p, bonus i ≤ 4*K)
    (hperim : ∑ i : Fin p, len i = 4*(p:ℤ)) :
    (p:ℤ) ≤ 16*K := by
  have h := weighted_phase_envelope sx sy len bonus s ell K hx hy haxial hcross hle hlen hbonus hperim
  have hc : 1 ≤ 16-3*s-ell := by omega
  have hp : 0 ≤ (p:ℤ) := by positivity
  have hm := mul_le_mul_of_nonneg_right hc hp
  nlinarith

end PrimePhaseEnvelope

namespace PrimeActualPhaseEnvelope
open scoped BigOperators
open PrimeCheckerboardMembership
open PrimeBoundaryCheckerboard

theorem board_axxy (p : ℕ) (ho : p%2=1) : axXY (board p)=1 := by
  classical
  have hχ : ∑ a∈Finset.range p, chi (a:ℤ)=1 := by
    rw [chi_range,ho]
    norm_num
  unfold axXY board
  rw [Finset.sum_image (fun x _ y _ h => toCellInj h)]
  change (∑ x ∈ (Finset.range p) ×ˢ (Finset.range p), chi (toCell x).1 * chi (toCell x).2) = _
  rw [Finset.sum_product]
  simp only [toCell]
  simp_rw [←Finset.mul_sum,hχ,mul_one]
  exact hχ

theorem axxy_sum_of_tiling {p : ℕ} (ho : p%2=1)
    (tiles : Fin p→Finset (ℤ×ℤ))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z : ℤ×ℤ,(∃ i,z∈tiles i)↔
      0≤z.1∧z.1<(p:ℤ)∧0≤z.2∧z.2<(p:ℤ)) :
    ∑ i:Fin p,axXY (tiles i)=1 := by
  classical
  have hdisj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint tiles := by
    intro i _ j _ hij
    exact hd i j hij
  have hu : (Finset.univ : Finset (Fin p)).biUnion tiles=board p := by
    ext z
    rw [board_mem,←hb]
    simp
  unfold axXY
  rw [←Finset.sum_biUnion hdisj,hu]
  exact board_axxy p ho

theorem axxy_move (P T : Finset (ℤ×ℤ)) (shift : ℤ×ℤ) (sx sy : ℤ) (swap : Bool)
    (hx : sx=1∨sx= -1) (hy : sy=1∨sy= -1)
    (hm : ∀ z, z∈T ↔ ∃ x∈P,z=move shift sx sy swap x) :
    axXY T=chi shift.1*chi shift.2*axXY P := by
  classical
  have hI : P.image (move shift sx sy swap)=T := by
    ext z
    rw [hm]
    simp only [Finset.mem_image,eq_comm]
  unfold axXY
  rw [←hI,Finset.sum_image (fun x _ y _ h => move_injective shift sx sy swap hx hy h)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  cases swap <;> simp only [move,Bool.false_eq_true,if_false,if_true,
    chi_add,chi_sign sx _ hx,chi_sign sy _ hy] <;> ring

/-- Actual tile phases give the separate axial/checkerboard totals, not
merely a combined score inequality. -/
theorem actual_phase_totals {p : ℕ} (ho : p%2=1)
    (P : Finset (ℤ×ℤ)) (tiles : Fin p→Finset (ℤ×ℤ))
    (shift : Fin p→ℤ×ℤ) (sx sy : Fin p→ℤ) (sw : Fin p→Bool)
    (hx : ∀ i,sx i=1∨sx i= -1) (hy : ∀ i,sy i=1∨sy i= -1)
    (hm : ∀ i z, z∈tiles i ↔ ∃x∈P,z=move (shift i) (sx i) (sy i) (sw i) x)
    (hd : ∀i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z : ℤ×ℤ,(∃i,z∈tiles i)↔0≤z.1∧z.1<(p:ℤ)∧0≤z.2∧z.2<(p:ℤ))
    (hX : axX P= -1) (hY : axY P= -3) (hZ : axXY P= -1) :
    let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
    let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
    (∑ i:Fin p,(-A i-3*B i))=2*(p:ℤ) ∧ (∑ i:Fin p,A i*B i)= -1 := by
  dsimp only
  let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
  let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
  have hc (i:Fin p) : A i*B i=chi (shift i).1*chi (shift i).2 := by
    unfold A B
    split_ifs <;> ring
  have hxy (i:Fin p) : axXY (tiles i)= -(A i*B i) := by
    rw [PrimeActualPhaseEnvelope.axxy_move P (tiles i) (shift i) (sx i) (sy i) (sw i) (hx i) (hy i) (hm i),hZ,hc]
    ring
  have hxySum := axxy_sum_of_tiling ho tiles hd hb
  simp_rw [hxy] at hxySum
  rw [Finset.sum_neg_distrib] at hxySum
  have hcross : (∑i:Fin p,A i*B i)= -1 := by omega
  have hscore (i:Fin p) : scoreTile (tiles i)=(-A i-3*B i)-(A i*B i) := by
    rw [score_move P (tiles i) (shift i) (sx i) (sy i) (sw i) (hx i) (hy i) (hm i),hX,hY,hZ,hc]
    unfold A B
    ring
  have hs := score_sum_of_tiling ho tiles hd hb
  simp_rw [hscore] at hs
  rw [Finset.sum_sub_distrib,hcross] at hs
  change (∑ i:Fin p,(-A i-3*B i))=2*(p:ℤ) ∧ (∑ i:Fin p,A i*B i)= -1
  exact ⟨by omega,hcross⟩

/-- Automatic corner counting converts the phase length inequality into
a fully board-level bound. Inputs concerning length and phase are local
prototype restrictions, not global incidence premises. -/
theorem board_phase_envelope {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (P : Finset (ℤ×ℤ)) (tiles : Fin p→Finset (ℤ×ℤ))
    (shift : Fin p→ℤ×ℤ) (sx sy : Fin p→ℤ) (sw : Fin p→Bool)
    (hx : ∀ i,sx i=1∨sx i= -1) (hy : ∀ i,sy i=1∨sy i= -1)
    (hm : ∀ i z, z∈tiles i ↔ ∃x∈P,z=move (shift i) (sx i) (sy i) (sw i) x)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ i,GridCut.Connected (tiles i))
    (hcong : ∀ i j,GridCut.Congruent (tiles i) (tiles j))
    (hd : ∀i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z : ℤ×ℤ,(∃i,z∈tiles i)↔0≤z.1∧z.1<(p:ℤ)∧0≤z.2∧z.2<(p:ℤ))
    (hns : ∃i,¬GridCut.Straight (tiles i))
    (hX : axX P= -1) (hY : axY P= -3) (hZ : axXY P= -1)
    (s ell : ℕ) (hle : s≤ell)
    (hmax : ∀i w,wallLen tiles i w≤ell)
    (hunique : ∀i, ((Finset.univ : Finset (Fin 4)).filter
      (fun w => s<wallLen tiles i w)).card≤1)
    (hphase : ∀ i w, s<wallLen tiles i w →
      chi (if sw i then (shift i).1 else (shift i).2)=1) :
    (16-3*(s:ℤ)-(ell:ℤ))*(p:ℤ)+((ell:ℤ)-(s:ℤ))≤16*(s:ℤ) := by
  classical
  let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
  let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
  have hA : ∀i,A i=1∨A i= -1 := fun i=>chi_cases _
  have hB : ∀i,B i=1∨B i= -1 := fun i=>chi_cases _
  obtain ⟨ha,hc⟩ := actual_phase_totals ho P tiles shift sx sy sw hx hy hm hd hb hX hY hZ
  have hnarrow := GridCut.narrow_of_nonstraight tiles hcard ht hb (GridCut.nonstraight_all tiles hcong hns)
  have hcommon := GridCut.common_span_of_congruent tiles hcong
  obtain ⟨hTouch,hCorner⟩ := GridCut.automatic_incidence hp tiles ht hd hb hnarrow hcommon
  let len := fun i : Fin p => (∑ w:Fin 4,wallLen tiles i w : ℕ)
  let bonus := fun i : Fin p => (s:ℤ)*(if touchCount (wallLen tiles i)=2 then 1 else 0)
  have htot : ∑ i:Fin p,(len i:ℤ)=4*(p:ℤ) := by
    exact_mod_cast four_wall_perimeter tiles (wall p) hd
      (fun w z hz => (hb z).mpr (wall_inside p hp w z hz)) (wall_card p)
  have hbon : (∑ i:Fin p,bonus i)≤4*(s:ℤ) := by
    unfold bonus
    rw [←Finset.mul_sum]
    have hh : (∑ i:Fin p,if touchCount (wallLen tiles i)=2 then (1:ℤ) else 0)≤4 := by
      exact_mod_cast (show (∑ i:Fin p,if touchCount (wallLen tiles i)=2 then (1:ℕ) else 0)≤4 by
        rw [indicator_count]; exact hCorner)
    nlinarith
  have hlocal (i:Fin p) : (len i:ℤ)≤(s:ℤ)+((ell:ℤ)-(s:ℤ))*(if B i=1 then 1 else 0)+bonus i := by
    let e := fun w : Fin 4 => if s<wallLen tiles i w then (1:ℕ) else 0
    have hpoint (w:Fin 4) : wallLen tiles i w≤s*(if 0<wallLen tiles i w then 1 else 0)+(ell-s)*e w := by
      have hm' := hmax i w
      unfold e
      split_ifs <;> omega
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun w _ => hpoint w)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,indicator_count] at hs
    change len i≤s*touchCount (wallLen tiles i)+(ell-s)*(∑ w:Fin 4,e w) at hs
    have hE : (∑ w:Fin 4,e w)≤(if B i=1 then 1 else 0) := by
      by_cases hh : B i=1
      · simp only [hh,if_true,e,indicator_count]
        exact hunique i
      · have hz (w:Fin 4) : e w=0 := by
          unfold e
          split_ifs with h
          · exact False.elim (hh (hphase i w h))
          · rfl
        simp [hz,hh]
    have hte : touchCount (wallLen tiles i)≤1+(if touchCount (wallLen tiles i)=2 then 1 else 0) := by
      have hh := hTouch i
      split_ifs <;> omega
    have h2 := Nat.add_le_add (Nat.mul_le_mul_left s hte) (Nat.mul_le_mul_left (ell-s) hE)
    have h3 := hs.trans h2
    unfold bonus
    exact_mod_cast (by simpa [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h3 :
      len i≤s+(ell-s)*(if B i=1 then 1 else 0)+s*(if touchCount (wallLen tiles i)=2 then 1 else 0))
  exact PrimePhaseEnvelope.weighted_phase_envelope A B (fun i=>(len i:ℤ)) bonus s ell s
    hA hB ha hc (by exact_mod_cast hle) hlocal hbon htot
end PrimeActualPhaseEnvelope
#print axioms PrimeActualPhaseEnvelope.board_phase_envelope
namespace GridCut
open scoped BigOperators
open PrimeBoundaryCheckerboard (wallLen touchCount indicator_count)

theorem corner_count_exact {p : ℕ} (hp : 1<p) (tiles : Fin p→Finset Cell)
    (ht : ∀ i,Connected (tiles i))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles) :
    ((Finset.univ : Finset (Fin p)).filter
      (fun i => touchCount (wallLen tiles i)=2)).card=4 := by
  classical
  obtain ⟨hTouch,hCorner⟩ := automatic_incidence (by omega : 0<p) tiles ht hd hb hn hc
  let D := (Finset.univ : Finset (Fin p)).filter (fun i=>touchCount (wallLen tiles i)=2)
  let point := fun c : Bool×Bool => (Level p c.1,Level p c.2)
  have hB (c : Bool×Bool) : Board p (point c) := by
    obtain ⟨a,b⟩ := c
    cases a <;> cases b <;> simp [point,Board,Level] <;> omega
  let owner := fun c : Bool×Bool => Classical.choose ((hb (point c)).mpr (hB c))
  have hown (c : Bool×Bool) : point c∈tiles (owner c) :=
    Classical.choose_spec ((hb (point c)).mpr (hB c))
  have hmem (c : Bool×Bool) : owner c∈D := by
    have hx : sideIndex false c.1∈touchSet tiles (owner c) :=
      (touch_iff (by omega : 0<p) tiles hb (owner c) false c.1).mpr
        ⟨point c,hown c,rfl⟩
    have hy : sideIndex true c.2∈touchSet tiles (owner c) :=
      (touch_iff (by omega : 0<p) tiles hb (owner c) true c.2).mpr
        ⟨point c,hown c,rfl⟩
    have hneq : sideIndex false c.1≠sideIndex true c.2 := by
      obtain ⟨a,b⟩ := c
      cases a <;> cases b <;> decide
    have hsub : {sideIndex false c.1,sideIndex true c.2}⊆touchSet tiles (owner c) := by
      intro s hs
      simp only [Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with rfl|rfl
      · exact hx
      · exact hy
    have hlow := Finset.card_le_card hsub
    rw [Finset.card_pair hneq] at hlow
    have hhigh := hTouch (owner c)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_antisymm hhigh hlow⟩
  let f : Bool×Bool→↥D := fun c=>⟨owner c,hmem c⟩
  have hinj : Function.Injective f := by
    intro a b he
    have he' : owner a=owner b := congrArg Subtype.val he
    have hspan := hn (owner a) (point a) (hown a) (point b) (by rw [he']; exact hown b)
    obtain ⟨ax,ay⟩ := a
    obtain ⟨bx,by'⟩ := b
    cases ax <;> cases ay <;> cases bx <;> cases by' <;>
      simp [point,Level,abs_of_nonneg (show (0:ℤ)≤(p:ℤ)-1 by omega), abs_of_nonpos (show (1:ℤ)-(p:ℤ)≤0 by omega)] at hspan ⊢
  have hl := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe] at hl
  have hlow : 4≤D.card := by simpa using hl
  exact le_antisymm hCorner hlow

/-- Every exterior tile contributes one incidence, and the four distinct
corner tiles contribute one additional incidence each. -/
theorem exterior_incidence_exact {p : ℕ} (hp : 1<p) (tiles : Fin p→Finset Cell)
    (ht : ∀ i,Connected (tiles i))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ i,z∈tiles i)↔Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles) :
    (∑ i:Fin p,touchCount (wallLen tiles i))=
    ((Finset.univ : Finset (Fin p)).filter (fun i=>0<touchCount (wallLen tiles i))).card+4 := by
  classical
  obtain ⟨hTouch,_⟩ := automatic_incidence (by omega : 0<p) tiles ht hd hb hn hc
  have hpoint (i:Fin p) : touchCount (wallLen tiles i)=
      (if 0<touchCount (wallLen tiles i) then (1:ℕ) else 0)+
      (if touchCount (wallLen tiles i)=2 then (1:ℕ) else 0) := by
    have h := hTouch i
    split_ifs <;> omega
  calc
    _ = ∑ i:Fin p, ((if 0<touchCount (wallLen tiles i) then (1:ℕ) else 0)+(if touchCount (wallLen tiles i)=2 then (1:ℕ) else 0)) := Finset.sum_congr rfl (fun i _ => hpoint i)
    _ = _ := by rw [Finset.sum_add_distrib,indicator_count,indicator_count,corner_count_exact hp tiles ht hd hb hn hc]
end GridCut
#print axioms GridCut.corner_count_exact
#print axioms GridCut.exterior_incidence_exact
namespace PrimeFaceTransport
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard

def extreme (P : Finset Cell) (n h : Bool) : Finset Cell :=
  P.filter (fun z => ∀ x∈P, if h then Coord n x ≤ Coord n z else Coord n z ≤ Coord n x)

def localNormal (sw n : Bool) : Bool := if sw then !n else n
def localHigh (sx sy : ℤ) (n h : Bool) : Bool :=
  if (if n then sy else sx) = -1 then !h else h

theorem coord_move (t : Cell) (sx sy : ℤ) (sw n : Bool) (x : Cell) :
    Coord n (move t sx sy sw x) =
      Coord n t + (if n then sy else sx) * Coord (localNormal sw n) x := by
  cases n <;> cases sw <;> rfl

theorem face_len {p : ℕ} (hp : 0<p)
    (P : Finset Cell) (tiles : Fin p→Finset Cell) (i : Fin p)
    (t : Cell) (sx sy : ℤ) (sw n h : Bool)
    (hx : sx=1∨sx= -1) (hy : sy=1∨sy= -1)
    (hm : ∀z,z∈tiles i ↔ ∃x∈P,z=move t sx sy sw x)
    (hb : ∀ z∈tiles i, Board p z) :
    wallLen tiles i (sideIndex n h) ≤ (extreme P (localNormal sw n) (localHigh sx sy n h)).card := by
  classical
  let E := extreme P (localNormal sw n) (localHigh sx sy n h)
  have hsub : tiles i ∩ wall p (sideIndex n h) ⊆ E.image (move t sx sy sw) := by
    intro z hz
    obtain ⟨ht,hw⟩ := Finset.mem_inter.mp hz
    obtain ⟨x,hP,hz⟩ := (hm z).mp ht
    have hw' := (wall_member_iff p hp n h z).mp hw |>.2
    apply Finset.mem_image.mpr
    refine ⟨x,Finset.mem_filter.mpr ⟨hP,?_⟩,hz.symm⟩
    intro y hyP
    have hB := board_coord (hb _ ((hm _).mpr ⟨y,hyP,rfl⟩)) n
    have hzx := hw'
    rw [hz,coord_move] at hzx
    rw [coord_move] at hB
    have hs : (if n then sy else sx)=1 ∨ (if n then sy else sx)= -1 := by
      cases n
      · exact hx
      · exact hy
    rcases hs with hs|hs <;> cases h <;>
      simp [localHigh,hs,Level] at hzx hB ⊢ <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le)

theorem sideIndex_surj (w : Fin 4) : ∃ n h, sideIndex n h=w := by
  have h : w.val=0 ∨ w.val=1 ∨ w.val=2 ∨ w.val=3 := by omega
  rcases h with h|h|h|h
  · exact ⟨true,false,Fin.ext h.symm⟩
  · exact ⟨true,true,Fin.ext h.symm⟩
  · exact ⟨false,false,Fin.ext h.symm⟩
  · exact ⟨false,true,Fin.ext h.symm⟩

theorem mapped_pair_inj (sx sy : ℤ) (sw : Bool) :
    Function.Injective (fun q : Bool×Bool => (localNormal sw q.1,localHigh sx sy q.1 q.2)) := by
  intro a b h
  have hn := congrArg Prod.fst h
  have hh := congrArg Prod.snd h
  have hn' : a.1=b.1 := by cases sw <;> simpa [localNormal] using hn
  have hh' : a.2=b.2 := by
    simp only [localHigh,hn'] at hh
    split_ifs at hh <;> simpa using hh
  exact Prod.ext hn' hh'

end PrimeFaceTransport

namespace PrimeFaceTransport
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard

/-- The uniquely large face is the bottom local y-face, lying at an even
integer coordinate. Other choices are obtained by reorienting the prototype. -/
theorem transport {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (P : Finset Cell) (tiles : Fin p→Finset Cell)
    (shift : Fin p→Cell) (sx sy : Fin p→ℤ) (sw : Fin p→Bool)
    (hx : ∀ i,sx i=1∨sx i= -1) (hy : ∀ i,sy i=1∨sy i= -1)
    (hm : ∀ i z,z∈tiles i ↔ ∃x∈P,z=move (shift i) (sx i) (sy i) (sw i) x)
    (hb : ∀i z,z∈tiles i → Board p z)
    (s ell : ℕ) (hle : s≤ell)
    (hsmall : ∀ n h : Bool, (n,h)≠(true,false) → (extreme P n h).card≤s)
    (hlarge : (extreme P true false).card≤ell)
    (heven : ∀z∈extreme P true false, chi z.2=1) :
    (∀i w,wallLen tiles i w≤ell) ∧
    (∀i, ((Finset.univ : Finset (Fin 4)).filter (fun w => s<wallLen tiles i w)).card≤1) ∧
    (∀ i w, s<wallLen tiles i w → chi (if sw i then (shift i).1 else (shift i).2)=1) := by
  classical
  have H (i : Fin p) (n h : Bool) := face_len hp P tiles i (shift i) (sx i) (sy i) (sw i) n h (hx i) (hy i) (hm i) (hb i)
  have long (i : Fin p) (n h : Bool) (hw : s<wallLen tiles i (sideIndex n h)) :
      (localNormal (sw i) n,localHigh (sx i) (sy i) n h)=(true,false) := by
    by_contra hn
    have hs := hsmall _ _ hn
    exact (not_lt_of_ge ((H i n h).trans hs)) hw
  refine ⟨?_,?_,?_⟩
  · intro i w
    obtain ⟨n,h,rfl⟩ := sideIndex_surj w
    by_cases he : (localNormal (sw i) n,localHigh (sx i) (sy i) n h)=(true,false)
    · have h1 : localNormal (sw i) n=true := congrArg Prod.fst he
      have h2 : localHigh (sx i) (sy i) n h=false := congrArg Prod.snd he
      exact (H i n h).trans (by simpa using (show (extreme P (localNormal (sw i) n) (localHigh (sx i) (sy i) n h)).card≤ell by rw [h1,h2]; exact hlarge))
    · exact (H i n h).trans ((hsmall _ _ he).trans hle)
  · intro i
    apply Finset.card_le_one.mpr
    intro a ha b hb'
    obtain ⟨n,h,rfl⟩ := sideIndex_surj a
    obtain ⟨n',h',rfl⟩ := sideIndex_surj b
    have e : (n,h)=(n',h') := mapped_pair_inj (sx i) (sy i) (sw i) ((long i n h (Finset.mem_filter.mp ha).2).trans (long i n' h' (Finset.mem_filter.mp hb').2).symm)
    exact congrArg (fun q : Bool×Bool => sideIndex q.1 q.2) e
  · intro i w hw
    obtain ⟨n,h,rfl⟩ := sideIndex_surj w
    have he := long i n h hw
    have hn := congrArg Prod.fst he
    have hh := congrArg Prod.snd he
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(tiles i∩wall p (sideIndex n h)).card by exact Nat.zero_lt_of_lt hw)
    obtain ⟨ht,hwall⟩ := Finset.mem_inter.mp hz
    obtain ⟨x,hxP,hzx⟩ := (hm i z).mp ht
    have hw' := (wall_member_iff p hp n h z).mp hwall |>.2
    rw [hzx,coord_move] at hw'
    have hs : (if n then sy i else sx i)=1 ∨ (if n then sy i else sx i)= -1 := by
      cases n
      · exact hx i
      · exact hy i
    have hxE : x∈extreme P (localNormal (sw i) n) (localHigh (sx i) (sy i) n h) := by
      apply Finset.mem_filter.mpr
      refine ⟨hxP,?_⟩
      intro y hyP
      have hB := board_coord (hb i _ ((hm i _).mpr ⟨y,hyP,rfl⟩)) n
      rw [coord_move] at hB
      rcases hs with hs|hs <;> cases h <;> simp [localHigh,hs,Level] at hw' hB ⊢ <;> omega
    change localNormal (sw i) n=true at hn
    change localHigh (sx i) (sy i) n h=false at hh
    rw [hn,hh] at hxE
    have hc := heven x hxE
    have hwallchi : chi (Level p h)=1 := by
      cases h <;> simp [Level,chi]
      omega
    rw [←hw',chi_add,chi_sign _ _ hs,hn] at hwallchi
    change chi (Coord n (shift i))*chi x.2=1 at hwallchi
    rw [hc,mul_one] at hwallchi
    cases hsw : sw i <;> cases n <;> simp [localNormal,hsw] at hn <;>
      simpa [Coord,hsw] using hwallchi
end PrimeFaceTransport
#print axioms PrimeFaceTransport.transport
namespace PrimeArbitraryPhase
open scoped BigOperators
open PrimeCheckerboardMembership PrimeBoundaryCheckerboard
theorem phase_totals {p : ℕ} (ho : p%2=1)
    (P : Finset (ℤ×ℤ)) (tiles : Fin p→Finset (ℤ×ℤ))
    (shift : Fin p→ℤ×ℤ) (sx sy : Fin p→ℤ) (sw : Fin p→Bool)
    (hx : ∀ i,sx i=1∨sx i= -1) (hy : ∀ i,sy i=1∨sy i= -1)
    (hm : ∀ i z, z∈tiles i ↔ ∃x∈P,z=move (shift i) (sx i) (sy i) (sw i) x)
    (hd : ∀i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z : ℤ×ℤ,(∃i,z∈tiles i)↔0≤z.1∧z.1<(p:ℤ)∧0≤z.2∧z.2<(p:ℤ)) :
    let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
    let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
    (axX P)*(∑i:Fin p,A i)+(axY P)*(∑i:Fin p,B i)=2*(p:ℤ) ∧
    (∑ i:Fin p,A i*B i)=axXY P ∧ (axXY P=1∨axXY P= -1) := by
  dsimp only
  let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
  let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
  have hc (i:Fin p) : A i*B i=chi (shift i).1*chi (shift i).2 := by
    unfold A B
    split_ifs <;> ring
  have hxy (i:Fin p) : axXY (tiles i)= axXY P*(A i*B i) := by
    rw [PrimeActualPhaseEnvelope.axxy_move P (tiles i) (shift i) (sx i) (sy i) (sw i) (hx i) (hy i) (hm i),hc]
    ring
  have hxySum := PrimeActualPhaseEnvelope.axxy_sum_of_tiling ho tiles hd hb
  simp_rw [hxy] at hxySum
  rw [←Finset.mul_sum] at hxySum
  have hz : axXY P=1∨axXY P= -1 := by
    exact Int.eq_one_or_neg_one_of_mul_eq_one hxySum
  have hcross : (∑i:Fin p,A i*B i)=axXY P := by
    rcases hz with h|h <;> rw [h] at hxySum ⊢ <;> linarith
  have hscore (i:Fin p) : scoreTile (tiles i)=axX P*A i+axY P*B i+axXY P*(A i*B i) := by
    rw [score_move P (tiles i) (shift i) (sx i) (sy i) (sw i) (hx i) (hy i) (hm i),hc]
    unfold A B
    ring
  have hs := score_sum_of_tiling ho tiles hd hb
  simp_rw [hscore] at hs
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,hxySum] at hs
  change (axX P)*(∑i:Fin p,A i)+(axY P)*(∑i:Fin p,B i)+1=2*(p:ℤ)+1 at hs
  refine ⟨?_,hcross,hz⟩
  change axX P*(∑i:Fin p,A i)+axY P*(∑i:Fin p,B i)=2*(p:ℤ)
  linarith only [hs]

theorem phase_count_bound {p : ℕ} (A B : Fin p→ℤ) (u v z : ℤ)
    (hu : 0≤u)
    (ha : ∀i,A i=1∨A i= -1) (hb : ∀i,B i=1∨B i= -1)
    (hax : -u*(∑i:Fin p,A i)-v*(∑i:Fin p,B i)=2*(p:ℤ))
    (hz : ∑i:Fin p,A i*B i=z) :
    2*(v-u)*(∑i:Fin p,if B i=1 then (1:ℤ) else 0) ≤ (v-2)*(p:ℤ)+u*z := by
  let X := ∑i:Fin p,A i
  let Y := ∑i:Fin p,B i
  have hpt (i:Fin p) : -A i-B i≤1+A i*B i := by
    rcases ha i with h|h <;> rcases hb i with h'|h' <;> norm_num [h,h']
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun i _ => hpt i)
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hz] at hsum
  change -X-Y≤(p:ℤ)+z at hsum
  have hI (i:Fin p) : 2*(if B i=1 then (1:ℤ) else 0)=B i+1 := by
    rcases hb i with h|h <;> norm_num [h]
  have hI' := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin p))) rfl (fun i _=>hI i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hI'
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hI'
  change 2*(∑i:Fin p,if B i=1 then (1:ℤ) else 0)=Y+(p:ℤ) at hI'
  change -u*X-v*Y=2*(p:ℤ) at hax
  have hm := mul_le_mul_of_nonneg_left hsum hu
  calc
    _ = (v-u)*(Y+(p:ℤ)) := by rw [←hI']; ring
    _ ≤ _ := by nlinarith
end PrimeArbitraryPhase
#print axioms PrimeArbitraryPhase.phase_totals
#print axioms PrimeArbitraryPhase.phase_count_bound

namespace PrimeArbitraryPhase
open scoped BigOperators
/-- A dual certificate for the four phase counts. A nonnegative
scaling factor D permits rational dual coefficients using only integers. -/
theorem phase_dual {p : ℕ}
    (A B : Fin p→ℤ) (x y z D a b c K : ℤ)
    (W : ℤ→ℤ→ℤ) (hD : 0≤D)
    (ha : ∀i,A i=1∨A i= -1) (hb : ∀i,B i=1∨B i= -1)
    (hax : x*(∑i:Fin p,A i)+y*(∑i:Fin p,B i)=2*(p:ℤ))
    (hz : ∑i:Fin p,A i*B i=z)
    (hbound : 4*(p:ℤ)≤(∑i:Fin p,W (A i) (B i))+K)
    (hdual : ∀ r t : ℤ, (r=1∨r= -1)→(t=1∨t= -1)→
      D*W r t≤a+b*(x*r+y*t)+c*r*t) :
    4*D*(p:ℤ)≤(a+2*b)*(p:ℤ)+c*z+D*K := by
  have h := mul_le_mul_of_nonneg_left hbound hD
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p)))
    (fun i _ => hdual (A i) (B i) (ha i) (hb i))
  have hsum' : D*(∑i:Fin p,W (A i) (B i))≤
      (p:ℤ)*a+b*(x*(∑i:Fin p,A i)+y*(∑i:Fin p,B i))+c*z := by
    simpa only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,hz] using hsum
  rw [hax] at hsum'
  nlinarith

/-- For fixed profile and an actual strict positive dual gap, the
corner contribution leaves only finitely many possible board primes. -/
theorem phase_dual_cutoff {p : ℕ} (D a b c z K : ℤ)
    (h : 4*D*(p:ℤ)≤(a+2*b)*(p:ℤ)+c*z+D*K)
    (hgap : a+2*b<4*D) :
    (p:ℤ)≤c*z+D*K := by
  have h' : 1≤4*D-a-2*b := by omega
  have hm := mul_le_mul_of_nonneg_right h' (show 0≤(p:ℤ) by positivity)
  nlinarith
end PrimeArbitraryPhase
#print axioms PrimeArbitraryPhase.phase_dual
#print axioms PrimeArbitraryPhase.phase_dual_cutoff
namespace PrimeGeneralFaceTransport
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard PrimeFaceTransport

def compatible (P : Finset Cell) (n h : Bool) (phase : ℤ) : Finset Cell :=
  (extreme P n h).filter (fun z => chi (Coord n z)=phase)

def cap (P : Finset Cell) (n : Bool) (phase : ℤ) : ℕ :=
  max (compatible P n false phase).card (compatible P n true phase).card

theorem face_compatible_len {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (P : Finset Cell) (tiles : Fin p→Finset Cell) (i : Fin p)
    (t : Cell) (sx sy : ℤ) (sw n h : Bool)
    (hx : sx=1∨sx= -1) (hy : sy=1∨sy= -1)
    (hm : ∀z,z∈tiles i ↔ ∃x∈P,z=move t sx sy sw x)
    (hb : ∀ z∈tiles i, Board p z) :
    wallLen tiles i (sideIndex n h) ≤
      (compatible P (localNormal sw n) (localHigh sx sy n h) (chi (Coord n t))).card := by
  classical
  let E := compatible P (localNormal sw n) (localHigh sx sy n h) (chi (Coord n t))
  have hsub : tiles i ∩ wall p (sideIndex n h) ⊆ E.image (move t sx sy sw) := by
    intro z hz
    obtain ⟨ht,hw⟩ := Finset.mem_inter.mp hz
    obtain ⟨x,hP,hz⟩ := (hm z).mp ht
    have hw' := (wall_member_iff p hp n h z).mp hw |>.2
    apply Finset.mem_image.mpr
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hP,?_⟩,?_⟩,hz.symm⟩
    · intro y hyP
      have hB := board_coord (hb _ ((hm _).mpr ⟨y,hyP,rfl⟩)) n
      have hzx := hw'
      rw [hz,coord_move] at hzx
      rw [coord_move] at hB
      have hs : (if n then sy else sx)=1 ∨ (if n then sy else sx)= -1 := by
        cases n
        · exact hx
        · exact hy
      rcases hs with hs|hs <;> cases h <;>
        simp [localHigh,hs,Level] at hzx hB ⊢ <;> omega
    · have hs : (if n then sy else sx)=1 ∨ (if n then sy else sx)= -1 := by
        cases n
        · exact hx
        · exact hy
      have hc : chi (Level p h)=1 := by
        cases h <;> simp [Level,chi]
        omega
      rw [←hw',hz,coord_move,chi_add,chi_sign _ _ hs] at hc
      rcases chi_cases (Coord n t) with h1|h1 <;>
        rcases chi_cases (Coord (localNormal sw n) x) with h2|h2 <;>
        simp [h1,h2] at hc ⊢
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem face_cap {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (P : Finset Cell) (tiles : Fin p→Finset Cell) (i : Fin p)
    (t : Cell) (sx sy : ℤ) (sw n h : Bool)
    (hx : sx=1∨sx= -1) (hy : sy=1∨sy= -1)
    (hm : ∀z,z∈tiles i ↔ ∃x∈P,z=move t sx sy sw x)
    (hb : ∀ z∈tiles i, Board p z) :
    wallLen tiles i (sideIndex n h) ≤ cap P (localNormal sw n) (chi (Coord n t)) := by
  apply (face_compatible_len hp ho P tiles i t sx sy sw n h hx hy hm hb).trans
  unfold cap
  cases localHigh sx sy n h
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem four_wall_sum (f : Fin 4→ℕ) :
    (∑ w:Fin 4,f w)=f (sideIndex false false)+f (sideIndex false true)+
      f (sideIndex true false)+f (sideIndex true true) := by
  have hU : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  rw [hU]
  have h0 : (0:Fin 4)∉({1,2,3}:Finset (Fin 4)) := by decide
  have h1 : (1:Fin 4)∉({2,3}:Finset (Fin 4)) := by decide
  have h2 : (2:Fin 4)∉({3}:Finset (Fin 4)) := by decide
  simp only [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_singleton, sideIndex, Bool.false_eq_true, if_false, if_true]
  omega

theorem two_normal_local (f : Fin 4→ℕ) (U V : ℕ)
    (hu : ∀ h:Bool,f (sideIndex false h)≤U)
    (hv : ∀ h:Bool,f (sideIndex true h)≤V)
    (hU : ¬(0<f (sideIndex false false) ∧ 0<f (sideIndex false true)))
    (hV : ¬(0<f (sideIndex true false) ∧ 0<f (sideIndex true true))) :
    (∑ w:Fin 4,f w)≤max U V + (if touchCount f=2 then min U V else 0) := by
  rw [four_wall_sum]
  have hcount : touchCount f =
    (if 0<f (sideIndex false false) then 1 else 0) +
    (if 0<f (sideIndex false true) then 1 else 0) +
    (if 0<f (sideIndex true false) then 1 else 0) +
    (if 0<f (sideIndex true true) then 1 else 0) := by
    unfold touchCount
    rw [←indicator_count,four_wall_sum]
  rw [hcount]
  have h00 := hu false
  have h01 := hu true
  have h10 := hv false
  have h11 := hv true
  by_cases h : U≤V <;> simp only [max_def,min_def,h,if_true,if_false] <;>
    split_ifs <;> omega

/-- Phase-dependent exact face capacities and corner bonuses for actual tilings. -/
theorem actual_local_capacity {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (P : Finset Cell) (tiles : Fin p→Finset Cell) (i : Fin p)
    (t : Cell) (sx sy : ℤ) (sw : Bool)
    (hx : sx=1∨sx= -1) (hy : sy=1∨sy= -1)
    (hm : ∀z,z∈tiles i ↔ ∃x∈P,z=move t sx sy sw x)
    (hn : Narrow tiles) (hb : ∀ z,(∃j,z∈tiles j)↔Board p z) :
    let X := cap P false (chi (if sw then t.2 else t.1))
    let Y := cap P true (chi (if sw then t.1 else t.2))
    (∑ w:Fin 4,wallLen tiles i w) ≤
      max X Y + (if touchCount (wallLen tiles i)=2 then min X Y else 0) := by
  let U := cap P (localNormal sw false) (chi (Coord false t))
  let V := cap P (localNormal sw true) (chi (Coord true t))
  have h := two_normal_local (wallLen tiles i) U V
    (fun h=>face_cap hp ho P tiles i t sx sy sw false h hx hy hm (fun z hz=>(hb z).mp ⟨i,hz⟩))
    (fun h=>face_cap hp ho P tiles i t sx sy sw true h hx hy hm (fun z hz=>(hb z).mp ⟨i,hz⟩))
    (by simpa [touchSet] using no_opposite_contacts hp tiles hn hb i false)
    (by simpa [touchSet] using no_opposite_contacts hp tiles hn hb i true)
  cases sw <;> simpa [U,V,localNormal,Coord,max_comm,min_comm] using h
end PrimeGeneralFaceTransport
#print axioms PrimeGeneralFaceTransport.actual_local_capacity

namespace PrimeGeneralFaceTransport
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard PrimeFaceTransport

def weight (P : Finset Cell) (A B : ℤ) : ℕ := max (cap P false A) (cap P true B)
def cornerMax (P : Finset Cell) : ℕ :=
  min (max (cap P false 1) (cap P false (-1))) (max (cap P true 1) (cap P true (-1)))

theorem corner_bound (P : Finset Cell) (A B : ℤ)
    (hA : A=1∨A= -1) (hB : B=1∨B= -1) :
    min (cap P false A) (cap P true B)≤cornerMax P := by
  apply min_le_min
  · rcases hA with h|h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _
  · rcases hB with h|h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _

/-- A global inequality using arbitrary phase-dependent prototype face lengths,
with at most four corner bonuses. No assumptions on the checkerboard scores. -/
theorem actual_phase_weight {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (P : Finset Cell) (tiles : Fin p→Finset Cell)
    (shift : Fin p→Cell) (sx sy : Fin p→ℤ) (sw : Fin p→Bool)
    (hx : ∀ i,sx i=1∨sx i= -1) (hy : ∀ i,sy i=1∨sy i= -1)
    (hm : ∀ i z,z∈tiles i ↔ ∃x∈P,z=move (shift i) (sx i) (sy i) (sw i) x)
    (ht : ∀ i,Connected (tiles i))
    (hn : Narrow tiles) (hc : CommonSpan tiles)
    (hd : ∀i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃i,z∈tiles i)↔Board p z) :
    let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
    let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
    4*p ≤ (∑i:Fin p,weight P (A i) (B i)) +4*cornerMax P := by
  classical
  dsimp only
  let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
  let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
  let flag := fun i : Fin p=> if touchCount (wallLen tiles i)=2 then (1:ℕ) else 0
  have hloc (i : Fin p) :
      (∑ w:Fin 4,wallLen tiles i w)≤ weight P (A i) (B i)+cornerMax P*flag i := by
    have h := actual_local_capacity hp ho P tiles i (shift i) (sx i) (sy i) (sw i)
      (hx i) (hy i) (hm i) hn hb
    have h' := corner_bound P (A i) (B i) (chi_cases _) (chi_cases _)
    change (∑ w:Fin 4,wallLen tiles i w)≤weight P (A i) (B i)+
      (if touchCount (wallLen tiles i)=2 then min (cap P false (A i)) (cap P true (B i)) else 0) at h
    unfold flag
    split_ifs at h ⊢ <;> simp_all
    omega
  have htot : (∑i:Fin p,∑w:Fin 4,wallLen tiles i w)=4*p :=
    four_wall_perimeter tiles (wall p) hd
      (fun w z hz => (hb z).mpr (wall_inside p hp w z hz)) (wall_card p)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun i _=>hloc i)
  rw [htot,Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  have hflag : (∑i:Fin p,flag i)≤4 := by
    unfold flag
    rw [indicator_count]
    exact (automatic_incidence hp tiles ht hd hb hn hc).2
  have hmul := Nat.mul_le_mul_left (cornerMax P) hflag
  change 4*p≤(∑i:Fin p,weight P (A i) (B i))+4*cornerMax P
  rw [Nat.mul_comm 4 (cornerMax P)]
  omega
end PrimeGeneralFaceTransport
#print axioms PrimeGeneralFaceTransport.actual_phase_weight
namespace PrimeArbitraryPhase
open scoped BigOperators
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard PrimeGeneralFaceTransport
/-- Four local parity-dependent phase capacities give a global dual
certificate for the entire actual tiling. Only the four explicit
inequalities at (±1, ±1) are needed for a shape-level certificate. -/
theorem actual_dual {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (P : Finset Cell) (tiles : Fin p→Finset Cell)
    (shift : Fin p→Cell) (sx sy : Fin p→ℤ) (sw : Fin p→Bool)
    (hx : ∀ i,sx i=1∨sx i= -1) (hy : ∀ i,sy i=1∨sy i= -1)
    (hm : ∀ i z,z∈tiles i ↔ ∃x∈P,z=move (shift i) (sx i) (sy i) (sw i) x)
    (hcard : ∀i,(tiles i).card=p) (ht : ∀i,Connected (tiles i))
    (hcong : ∀i j,Congruent (tiles i) (tiles j))
    (hd : ∀i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃i,z∈tiles i)↔Board p z)
    (hns : ∃i,¬Straight (tiles i))
    (D a b c : ℤ) (hD : 0≤D)
    (hdual : ∀ r t : ℤ, (r=1∨r= -1)→(t=1∨t= -1)→
      D*(weight P r t:ℤ)≤a+b*(axX P*r+axY P*t)+c*r*t) :
    4*D*(p:ℤ)≤(a+2*b)*(p:ℤ)+c*axXY P+4*D*(cornerMax P:ℤ) := by
  classical
  let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
  let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
  have hn := narrow_of_nonstraight tiles hcard ht hb (nonstraight_all tiles hcong hns)
  have hc := common_span_of_congruent tiles hcong
  have hw := actual_phase_weight hp ho P tiles shift sx sy sw hx hy hm ht hn hc hd hb
  change 4*p≤(∑i:Fin p,weight P (A i) (B i))+4*cornerMax P at hw
  have hwi : 4*(p:ℤ)≤(∑i:Fin p,(weight P (A i) (B i):ℤ))+4*(cornerMax P:ℤ) := by exact_mod_cast hw
  obtain ⟨hax,hz,_⟩ := phase_totals ho P tiles shift sx sy sw hx hy hm hd hb
  change axX P*(∑i:Fin p,A i)+axY P*(∑i:Fin p,B i)=2*(p:ℤ) at hax
  change (∑i:Fin p,A i*B i)=axXY P at hz
  have h := phase_dual A B (axX P) (axY P) (axXY P) D a b c (4*cornerMax P)
    (fun r t=>(weight P r t:ℤ)) hD (fun i=>chi_cases _) (fun i=>chi_cases _) hax hz hwi hdual
  linarith
end PrimeArbitraryPhase
#print axioms PrimeArbitraryPhase.actual_dual
namespace PrimeOccupiedCorner
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard PrimeFaceTransport PrimeGeneralFaceTransport

def pairCap (P : Finset Cell) (hx hy : Bool) (A B : ℤ) : ℕ :=
  if ((compatible P false hx A) ∩ (compatible P true hy B)).Nonempty
  then min (compatible P false hx A).card (compatible P true hy B).card
  else 0

def cornerCap (P : Finset Cell) (A B : ℤ) : ℕ :=
  max (max (pairCap P false false A B) (pairCap P false true A B))
      (max (pairCap P true false A B) (pairCap P true true A B))

def allCornerCap (P : Finset Cell) : ℕ :=
  max (max (cornerCap P 1 1) (cornerCap P 1 (-1)))
      (max (cornerCap P (-1) 1) (cornerCap P (-1) (-1)))

theorem pair_le_corner (P : Finset Cell) (hx hy : Bool) (A B : ℤ) :
    pairCap P hx hy A B≤cornerCap P A B := by
  unfold cornerCap
  cases hx <;> cases hy
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem corner_le_all (P : Finset Cell) (A B : ℤ)
    (hA : A=1∨A= -1) (hB : B=1∨B= -1) :
    cornerCap P A B≤allCornerCap P := by
  unfold allCornerCap
  rcases hA with hA|hA <;> rcases hB with hB|hB <;> rw [hA,hB]
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem preimage_compatible {p : ℕ} (ho : p%2=1)
    (P : Finset Cell) (tiles : Fin p→Finset Cell) (i : Fin p)
    (t : Cell) (sx sy : ℤ) (sw n h : Bool)
    (hx : sx=1∨sx= -1) (hy : sy=1∨sy= -1)
    (hm : ∀z,z∈tiles i ↔ ∃x∈P,z=move t sx sy sw x)
    (hb : ∀ z∈tiles i, Board p z)
    (x : Cell) (hP : x∈P)
    (hwall : Coord n (move t sx sy sw x)=Level p h) :
    x∈compatible P (localNormal sw n) (localHigh sx sy n h) (chi (Coord n t)) := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hP,?_⟩,?_⟩
  · intro y hyP
    have hB := board_coord (hb _ ((hm _).mpr ⟨y,hyP,rfl⟩)) n
    rw [coord_move] at hwall hB
    have hs : (if n then sy else sx)=1 ∨ (if n then sy else sx)= -1 := by
      cases n
      · exact hx
      · exact hy
    rcases hs with hs|hs <;> cases h <;>
      simp [localHigh,hs,Level] at hwall hB ⊢ <;> omega
  · have hs : (if n then sy else sx)=1 ∨ (if n then sy else sx)= -1 := by
      cases n
      · exact hx
      · exact hy
    have hc : chi (Level p h)=1 := by
      cases h <;> simp [Level,chi]
      omega
    rw [←hwall,coord_move,chi_add,chi_sign _ _ hs] at hc
    rcases chi_cases (Coord n t) with h1|h1 <;>
      rcases chi_cases (Coord (localNormal sw n) x) with h2|h2 <;>
      simp [h1,h2] at hc ⊢

theorem wall_sum_pair (f : Fin 4→ℕ) (fx fy : Bool)
    (hX : ¬(0<f (sideIndex false false) ∧ 0<f (sideIndex false true)))
    (hY : ¬(0<f (sideIndex true false) ∧ 0<f (sideIndex true true)))
    (hx : 0<f (sideIndex false fx)) (hy : 0<f (sideIndex true fy)) :
    (∑w:Fin 4,f w)=f (sideIndex false fx)+f (sideIndex true fy) := by
  rw [four_wall_sum]
  cases fx <;> cases fy <;> omega

theorem actual_corner_local {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (P : Finset Cell) (tiles : Fin p→Finset Cell) (i : Fin p)
    (t : Cell) (sx sy : ℤ) (sw : Bool)
    (hx : sx=1∨sx= -1) (hy : sy=1∨sy= -1)
    (hm : ∀z,z∈tiles i ↔ ∃x∈P,z=move t sx sy sw x)
    (ht : ∀ i,Connected (tiles i)) (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hn : Narrow tiles) (hc : CommonSpan tiles)
    (hb : ∀ z,(∃j,z∈tiles j)↔Board p z) :
    let A := chi (if sw then t.2 else t.1)
    let B := chi (if sw then t.1 else t.2)
    (∑ w:Fin 4,wallLen tiles i w)≤weight P A B +
      (if touchCount (wallLen tiles i)=2 then cornerCap P A B else 0) := by
  classical
  dsimp only
  let A := chi (if sw then t.2 else t.1)
  let B := chi (if sw then t.1 else t.2)
  by_cases htwo : touchCount (wallLen tiles i)=2
  · rw [if_pos htwo]
    have hoX := no_opposite_contacts hp tiles hn hb i false
    have hoY := no_opposite_contacts hp tiles hn hb i true
    obtain ⟨fx,fy,hfx,hfy⟩ := (four_side_count (touchSet tiles i) hoX hoY).2 htwo
    obtain ⟨a,ha,ha'⟩ := (touch_iff hp tiles hb i false fx).mp hfx
    obtain ⟨b,hb',hb''⟩ := (touch_iff hp tiles hb i true fy).mp hfy
    have hcorner := all_corner_contains hp tiles ht hd hb hn hc i fx fy a b ha hb' ha' hb''
    obtain ⟨x,hxP,hxe⟩ := (hm _).mp hcorner
    have hfx' : Coord false (move t sx sy sw x)=Level p fx := by rw [←hxe]; rfl
    have hfy' : Coord true (move t sx sy sw x)=Level p fy := by rw [←hxe]; rfl
    have hxC := preimage_compatible ho P tiles i t sx sy sw false fx hx hy hm
      (fun z hz=>(hb z).mp ⟨i,hz⟩) x hxP hfx'
    have hyC := preimage_compatible ho P tiles i t sx sy sw true fy hx hy hm
      (fun z hz=>(hb z).mp ⟨i,hz⟩) x hxP hfy'
    have hL := face_compatible_len hp ho P tiles i t sx sy sw false fx hx hy hm
      (fun z hz=>(hb z).mp ⟨i,hz⟩)
    have hR := face_compatible_len hp ho P tiles i t sx sy sw true fy hx hy hm
      (fun z hz=>(hb z).mp ⟨i,hz⟩)
    have hsum := wall_sum_pair (wallLen tiles i) fx fy
      (by simpa [touchSet] using hoX) (by simpa [touchSet] using hoY)
      (Finset.mem_filter.mp hfx).2 (Finset.mem_filter.mp hfy).2
    rw [hsum]
    have hU := face_cap hp ho P tiles i t sx sy sw false fx hx hy hm
      (fun z hz=>(hb z).mp ⟨i,hz⟩)
    have hV := face_cap hp ho P tiles i t sx sy sw true fy hx hy hm
      (fun z hz=>(hb z).mp ⟨i,hz⟩)
    let L := wallLen tiles i (sideIndex false fx)
    let R := wallLen tiles i (sideIndex true fy)
    have hM : max L R≤weight P A B := by
      cases sw <;> simp only [localNormal,Coord,Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true] at hU hV <;>
        unfold weight A B <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        exact max_le (hU.trans (by first | exact le_max_left _ _ | exact le_max_right _ _))
          (hV.trans (by first | exact le_max_left _ _ | exact le_max_right _ _))
    have hm' : min L R≤cornerCap P A B := by
      cases sw
      · let u := localHigh sx sy false fx
        let v := localHigh sx sy true fy
        have he : ((compatible P false u A) ∩ (compatible P true v B)).Nonempty := by
          exact ⟨x,Finset.mem_inter.mpr ⟨hxC,hyC⟩⟩
        have h := pair_le_corner P u v A B
        unfold pairCap at h
        rw [if_pos he] at h
        exact (min_le_min hL hR).trans h
      · let u := localHigh sx sy true fy
        let v := localHigh sx sy false fx
        have he : ((compatible P false u A) ∩ (compatible P true v B)).Nonempty := by
          exact ⟨x,Finset.mem_inter.mpr ⟨hyC,hxC⟩⟩
        have h := pair_le_corner P u v A B
        unfold pairCap at h
        rw [if_pos he] at h
        rw [min_comm L R]
        exact (min_le_min hR hL).trans h
    change L+R≤weight P A B+cornerCap P A B
    omega
  · rw [if_neg htwo,add_zero]
    have hh := actual_local_capacity hp ho P tiles i t sx sy sw hx hy hm hn hb
    simpa [weight,htwo] using hh

end PrimeOccupiedCorner
#print axioms PrimeOccupiedCorner.actual_corner_local

namespace PrimeOccupiedCorner
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard PrimeFaceTransport PrimeGeneralFaceTransport

/-- All corner penalties may now be charged only to actual prototype corner
types, with parity-matching intersecting faces. -/
theorem actual_corner_weight {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (P : Finset Cell) (tiles : Fin p→Finset Cell)
    (shift : Fin p→Cell) (sx sy : Fin p→ℤ) (sw : Fin p→Bool)
    (hx : ∀ i,sx i=1∨sx i= -1) (hy : ∀ i,sy i=1∨sy i= -1)
    (hm : ∀ i z,z∈tiles i ↔ ∃x∈P,z=move (shift i) (sx i) (sy i) (sw i) x)
    (ht : ∀ i,Connected (tiles i))
    (hn : Narrow tiles) (hc : CommonSpan tiles)
    (hd : ∀i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃i,z∈tiles i)↔Board p z) :
    let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
    let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
    4*p ≤ (∑i:Fin p,weight P (A i) (B i)) +4*allCornerCap P := by
  classical
  dsimp only
  let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
  let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
  let flag := fun i : Fin p=> if touchCount (wallLen tiles i)=2 then (1:ℕ) else 0
  have hloc (i : Fin p) :
      (∑ w:Fin 4,wallLen tiles i w)≤ weight P (A i) (B i)+allCornerCap P*flag i := by
    have h := actual_corner_local hp ho P tiles i (shift i) (sx i) (sy i) (sw i)
      (hx i) (hy i) (hm i) ht hd hn hc hb
    have h' := corner_le_all P (A i) (B i) (chi_cases _) (chi_cases _)
    change (∑ w:Fin 4,wallLen tiles i w)≤weight P (A i) (B i)+
      (if touchCount (wallLen tiles i)=2 then cornerCap P (A i) (B i) else 0) at h
    unfold flag
    split_ifs at h ⊢ <;> simp_all
    omega
  have htot : (∑i:Fin p,∑w:Fin 4,wallLen tiles i w)=4*p :=
    four_wall_perimeter tiles (wall p) hd
      (fun w z hz => (hb z).mpr (wall_inside p hp w z hz)) (wall_card p)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun i _=>hloc i)
  rw [htot,Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  have hflag : (∑i:Fin p,flag i)≤4 := by
    unfold flag
    rw [indicator_count]
    exact (automatic_incidence hp tiles ht hd hb hn hc).2
  have hmul := Nat.mul_le_mul_left (allCornerCap P) hflag
  change 4*p≤(∑i:Fin p,weight P (A i) (B i))+4*allCornerCap P
  rw [Nat.mul_comm 4 (allCornerCap P)]
  omega

theorem pairCap_le (P : Finset Cell) (hx hy : Bool) (A B : ℤ) :
    pairCap P hx hy A B≤min (cap P false A) (cap P true B) := by
  unfold pairCap
  split_ifs
  · apply min_le_min
    · cases hx
      · exact le_max_left _ _
      · exact le_max_right _ _
    · cases hy
      · exact le_max_left _ _
      · exact le_max_right _ _
  · omega

theorem cornerCap_le (P : Finset Cell) (A B : ℤ) :
    cornerCap P A B≤min (cap P false A) (cap P true B) := by
  unfold cornerCap
  exact max_le (max_le (pairCap_le P false false A B) (pairCap_le P false true A B))
    (max_le (pairCap_le P true false A B) (pairCap_le P true true A B))

theorem allCornerCap_le (P : Finset Cell) : allCornerCap P≤cornerMax P := by
  unfold allCornerCap
  apply max_le <;> apply max_le <;> apply (cornerCap_le P _ _).trans <;>
    apply corner_bound P <;> decide

def witness : Finset Cell := {(1,0),(2,0),(3,0),(0,1),(1,1),(2,1),
  (0,2),(1,2),(2,2),(3,2),(0,3),(1,3),(2,3),(3,3),(4,3),(3,4),(4,4)}

theorem witness_strict : allCornerCap witness=2 ∧ cornerMax witness=3 := by decide

end PrimeOccupiedCorner
#print axioms PrimeOccupiedCorner.actual_corner_weight
#print axioms PrimeOccupiedCorner.allCornerCap_le
#print axioms PrimeOccupiedCorner.witness_strict

namespace PrimeArbitraryPhase
open scoped BigOperators
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard PrimeGeneralFaceTransport PrimeOccupiedCorner
theorem actual_occupied_dual {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (P : Finset Cell) (tiles : Fin p→Finset Cell)
    (shift : Fin p→Cell) (sx sy : Fin p→ℤ) (sw : Fin p→Bool)
    (hx : ∀ i,sx i=1∨sx i= -1) (hy : ∀ i,sy i=1∨sy i= -1)
    (hm : ∀ i z,z∈tiles i ↔ ∃x∈P,z=move (shift i) (sx i) (sy i) (sw i) x)
    (hcard : ∀i,(tiles i).card=p) (ht : ∀i,Connected (tiles i))
    (hcong : ∀i j,Congruent (tiles i) (tiles j))
    (hd : ∀i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃i,z∈tiles i)↔Board p z)
    (hns : ∃i,¬Straight (tiles i))
    (D a b c : ℤ) (hD : 0≤D)
    (hdual : ∀ r t : ℤ, (r=1∨r= -1)→(t=1∨t= -1)→
      D*(weight P r t:ℤ)≤a+b*(axX P*r+axY P*t)+c*r*t) :
    4*D*(p:ℤ)≤(a+2*b)*(p:ℤ)+c*axXY P+4*D*(allCornerCap P:ℤ) := by
  classical
  let A := fun i=>chi (if sw i then (shift i).2 else (shift i).1)
  let B := fun i=>chi (if sw i then (shift i).1 else (shift i).2)
  have hn := narrow_of_nonstraight tiles hcard ht hb (nonstraight_all tiles hcong hns)
  have hc := common_span_of_congruent tiles hcong
  have hw := actual_corner_weight hp ho P tiles shift sx sy sw hx hy hm ht hn hc hd hb
  change 4*p≤(∑i:Fin p,weight P (A i) (B i))+4*allCornerCap P at hw
  have hwi : 4*(p:ℤ)≤(∑i:Fin p,(weight P (A i) (B i):ℤ))+4*(allCornerCap P:ℤ) := by exact_mod_cast hw
  obtain ⟨hax,hz,_⟩ := phase_totals ho P tiles shift sx sy sw hx hy hm hd hb
  change axX P*(∑i:Fin p,A i)+axY P*(∑i:Fin p,B i)=2*(p:ℤ) at hax
  change (∑i:Fin p,A i*B i)=axXY P at hz
  have h := phase_dual A B (axX P) (axY P) (axXY P) D a b c (4*allCornerCap P)
    (fun r t=>(weight P r t:ℤ)) hD (fun i=>chi_cases _) (fun i=>chi_cases _) hax hz hwi hdual
  linarith

/-- A shape-only exclusion. This obtains all transformations from the
actual congruence relations, with no assumed placement phase data. -/
theorem prototype_dual {p : ℕ} (hp : 0<p) (ho : p%2=1)
    (tiles : Fin p→Finset Cell) (j : Fin p)
    (hcard : ∀i,(tiles i).card=p) (ht : ∀i,Connected (tiles i))
    (hcong : ∀i k,Congruent (tiles i) (tiles k))
    (hd : ∀i k,i≠k→Disjoint (tiles i) (tiles k))
    (hb : ∀ z,(∃i,z∈tiles i)↔Board p z)
    (hns : ∃i,¬Straight (tiles i))
    (D a b c : ℤ) (hD : 0≤D)
    (hdual : ∀ r t : ℤ, (r=1∨r= -1)→(t=1∨t= -1)→
      D*(weight (tiles j) r t:ℤ)≤a+b*(axX (tiles j)*r+axY (tiles j)*t)+c*r*t) :
    4*D*(p:ℤ)≤(a+2*b)*(p:ℤ)+c*axXY (tiles j)+4*D*(allCornerCap (tiles j):ℤ) := by
  classical
  have H (i:Fin p) := hcong j i
  choose shift sx sy sw hx hy hm using H
  have hm' (i:Fin p) (z:Cell) : z∈tiles i ↔ ∃x∈tiles j,z=move (shift i) (sx i) (sy i) (sw i) x := by
    rw [hm]
    cases hsw : sw i <;> simp [move]
  exact actual_occupied_dual hp ho (tiles j) tiles shift sx sy sw hx hy hm' hcard ht hcong hd hb hns D a b c hD hdual
end PrimeArbitraryPhase
#print axioms PrimeArbitraryPhase.actual_occupied_dual
#print axioms PrimeArbitraryPhase.prototype_dual
namespace GridCut

def Walk (P : Cell→Prop) (a b : Cell) : Prop :=
  Relation.ReflTransGen (fun a b : Cell => P a ∧ P b ∧ Adj a b) a b

theorem adj_reverse {a b : Cell} (h : Adj a b) : Adj b a := by
  unfold Adj at *
  rw [abs_sub_comm b.1 a.1,abs_sub_comm b.2 a.2]
  exact h

theorem walk_symm {P : Cell→Prop} {a b : Cell} (h : Walk P a b) : Walk P b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail z w _ e ih =>
    exact (Relation.ReflTransGen.single ⟨e.2.1,e.1,adj_reverse e.2.2⟩).trans ih

theorem walk_line_nat (P : Cell→Prop) (f : ℤ→Cell)
    (hstep : ∀ x, Adj (f x) (f (x+1))) (a : ℤ) (n : ℕ)
    (h : ∀ k : ℕ,k≤n → P (f (a+(k:ℤ)))) :
    Walk P (f a) (f (a+(n:ℤ))) := by
  induction n with
  | zero =>
    simpa [Walk] using (Relation.ReflTransGen.refl :
      Relation.ReflTransGen (fun a b : Cell => P a ∧ P b ∧ Adj a b) (f a) (f a))
  | succ n ih =>
    have hprev := ih (fun k hk => h k (by omega))
    have ha := h n (by omega)
    have hb := h (n+1) (by omega)
    have hh : a+((n+1:ℕ):ℤ)=(a+(n:ℤ))+1 := by omega
    have hs := hstep (a+(n:ℤ))
    rw [← hh] at hs
    exact Relation.ReflTransGen.tail hprev ⟨ha,hb,hs⟩

theorem walk_line (P : Cell→Prop) (f : ℤ→Cell)
    (hstep : ∀ x, Adj (f x) (f (x+1))) (a b : ℤ)
    (h : ∀ x,min a b≤x → x≤max a b → P (f x)) :
    Walk P (f a) (f b) := by
  by_cases hh : a≤b
  · have he : a+((b-a).toNat:ℤ)=b := by omega
    have hw := walk_line_nat P f hstep a (b-a).toNat (by
      intro k hk
      apply h
      · rw [min_eq_left hh]; omega
      · rw [max_eq_right hh]; omega)
    rw [he] at hw
    exact hw
  · have hh' : b≤a := by omega
    have he : b+((a-b).toNat:ℤ)=a := by omega
    have hw := walk_line_nat P f hstep b (a-b).toNat (by
      intro k hk
      apply h
      · rw [min_eq_right hh']; omega
      · rw [max_eq_left hh']; omega)
    rw [he] at hw
    exact walk_symm hw

theorem walk_horizontal (P : Cell→Prop) (a b y : ℤ)
    (h : ∀ x,min a b≤x→x≤max a b→P (x,y)) :
    Walk P (a,y) (b,y) :=
  walk_line P (fun x => (x,y)) (by intro x; simp [Adj]) a b h

theorem walk_vertical (P : Cell→Prop) (x a b : ℤ)
    (h : ∀ y,min a b≤y→y≤max a b→P (x,y)) :
    Walk P (x,a) (x,b) :=
  walk_line P (fun y => (x,y)) (by intro y; simp [Adj]) a b h

def OutsideBox (l r b t : ℤ) (z : Cell) : Prop :=
  z.1<l ∨ r<z.1 ∨ z.2<b ∨ t<z.2

/-- All board cells outside a box which leaves room on one face per axis
communicate through an exterior row and column. -/
theorem outside_box_walk {p : ℕ} (P : Cell→Prop) (l r b t : ℤ)
    (qx qy : ℤ) (hqB : Board p (qx,qy))
    (hqx : qx<l ∨ r<qx) (hqy : qy<b ∨ t<qy)
    (hP : ∀ z,Board p z→OutsideBox l r b t z→P z)
    (z : Cell) (hzB : Board p z) (hzO : OutsideBox l r b t z) :
    Walk P (qx,qy) z := by
  have hq := hqB
  have hz := hzB
  unfold Board at hq hz
  rcases hzO with hx|hx|hy|hy
  · have h1 := walk_horizontal P qx z.1 qy (by
        intro x hxl hxr
        apply hP
        · unfold Board
          dsimp
          omega
        · unfold OutsideBox
          dsimp
          omega)
    have h2 := walk_vertical P z.1 qy z.2 (by
        intro y hyl hyr
        apply hP
        · unfold Board
          dsimp
          omega
        · exact Or.inl hx)
    exact h1.trans h2
  · have h1 := walk_horizontal P qx z.1 qy (by
        intro x hxl hxr
        apply hP
        · unfold Board
          dsimp
          omega
        · unfold OutsideBox
          dsimp
          omega)
    have h2 := walk_vertical P z.1 qy z.2 (by
        intro y hyl hyr
        apply hP
        · unfold Board
          dsimp
          omega
        · exact Or.inr (Or.inl hx))
    exact h1.trans h2
  · have h1 := walk_vertical P qx qy z.2 (by
        intro y hyl hyr
        apply hP
        · unfold Board
          dsimp
          omega
        · unfold OutsideBox
          dsimp
          omega)
    have h2 := walk_horizontal P qx z.1 z.2 (by
        intro x hxl hxr
        apply hP
        · unfold Board
          dsimp
          omega
        · exact Or.inr (Or.inr (Or.inl hy)))
    exact h1.trans h2
  · have h1 := walk_vertical P qx qy z.2 (by
        intro y hyl hyr
        apply hP
        · unfold Board
          dsimp
          omega
        · unfold OutsideBox
          dsimp
          omega)
    have h2 := walk_horizontal P qx z.1 z.2 (by
        intro x hxl hxr
        apply hP
        · unfold Board
          dsimp
          omega
        · exact Or.inr (Or.inr (Or.inr hy)))
    exact h1.trans h2

end GridCut

#print axioms GridCut.walk_line
#print axioms GridCut.outside_box_walk

namespace GridCut

def Complement (p : ℕ) (P : Finset Cell) (z : Cell) : Prop :=
  Board p z ∧ z∉P

/-- Full complement connectivity from actual tiling + bounding-box room
and common maximal span, without using any Jordan or ray theorem. -/
theorem complement_connected_of_box {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell) (i : Fin p)
    (ht : ∀ j,Connected (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (l r b t : ℤ)
    (hroomX : 0<l ∨ r+1<(p:ℤ))
    (hroomY : 0<b ∨ t+1<(p:ℤ))
    (hbox : ∀ z∈tiles i,l≤z.1 ∧ z.1≤r ∧ b≤z.2 ∧ z.2≤t)
    (hspan : ∀ j,∃ u∈tiles j,∃ v∈tiles j,
      max (r-l) (t-b)≤|u.1-v.1| ∨ max (r-l) (t-b)≤|u.2-v.2|) :
    ∃ q, Complement p (tiles i) q ∧
      ∀ z,Complement p (tiles i) z→Walk (Complement p (tiles i)) q z := by
  let G := Complement p (tiles i)
  let qx : ℤ := if 0<l then 0 else (p:ℤ)-1
  let qy : ℤ := if 0<b then 0 else (p:ℤ)-1
  let q : Cell := (qx,qy)
  have hqB : Board p q := by
    unfold Board q qx qy
    dsimp
    split_ifs <;> omega
  have hqx : qx<l ∨ r<qx := by unfold qx; split_ifs <;> omega
  have hqy : qy<b ∨ t<qy := by unfold qy; split_ifs <;> omega
  have hG : ∀ z,Board p z→OutsideBox l r b t z→G z := by
    intro z hz ho
    refine ⟨hz,?_⟩
    intro h
    have hh := hbox z h
    unfold OutsideBox at ho
    omega
  have hGq : G q := hG q hqB (by unfold OutsideBox q; dsimp; omega)
  let Q : Cell→Prop := fun z => G z ∧ ¬Walk G q z
  have houtside : ∀ z,Board p z→OutsideBox l r b t z→Walk G q z :=
    outside_box_walk G l r b t qx qy hqB hqx hqy hG
  have hclose : ∀ z,Q z→∀ w,G w→Adj z w→Q w := by
    intro z hz w hw ha
    refine ⟨hw,?_⟩
    intro h
    exact hz.2 (Relation.ReflTransGen.tail h ⟨hw,hz.1,adj_reverse ha⟩)
  have hQbox : ∀ z,Q z→l≤z.1 ∧ z.1≤r ∧ b≤z.2 ∧ z.2≤t := by
    intro z hz
    have hn : ¬OutsideBox l r b t z := fun h => hz.2 (houtside z hz.1.1 h)
    unfold OutsideBox at hn
    omega
  have hstep_out : ∀ z,Q z→∀ w,Board p w→OutsideBox l r b t w→Adj z w→False := by
    intro z hz w hw ho ha
    exact (hclose z hz w (hG w hw ho) ha).2 (houtside w hw ho)
  have hQl : 0<l→∀ z,Q z→l<z.1 := by
    intro hl z hz
    have h := hQbox z hz
    have hB := hz.1.1
    unfold Board at hB
    by_contra! hn
    apply hstep_out z hz (z.1-1,z.2)
    · unfold Board
      dsimp
      omega
    · exact Or.inl (by dsimp; omega)
    · simp [Adj]
  have hQr : r+1<(p:ℤ)→∀ z,Q z→z.1<r := by
    intro hr z hz
    have h := hQbox z hz
    have hB := hz.1.1
    unfold Board at hB
    by_contra! hn
    apply hstep_out z hz (z.1+1,z.2)
    · unfold Board
      dsimp
      omega
    · exact Or.inr (Or.inl (by dsimp; omega))
    · simp [Adj]
  have hQb : 0<b→∀ z,Q z→b<z.2 := by
    intro hb' z hz
    have h := hQbox z hz
    have hB := hz.1.1
    unfold Board at hB
    by_contra! hn
    apply hstep_out z hz (z.1,z.2-1)
    · unfold Board
      dsimp
      omega
    · exact Or.inr (Or.inr (Or.inl (by dsimp; omega)))
    · simp [Adj]
  have hQt : t+1<(p:ℤ)→∀ z,Q z→z.2<t := by
    intro ht' z hz
    have h := hQbox z hz
    have hB := hz.1.1
    unfold Board at hB
    by_contra! hn
    apply hstep_out z hz (z.1,z.2+1)
    · unfold Board
      dsimp
      omega
    · exact Or.inr (Or.inr (Or.inr (by dsimp; omega)))
    · simp [Adj]
  have hsmall (u v : Cell) (hu : Q u) (hv : Q v) :
      |u.1-v.1|<max (r-l) (t-b) ∧ |u.2-v.2|<max (r-l) (t-b) := by
    have huB := hQbox u hu
    have hvB := hQbox v hv
    have hx : |u.1-v.1|<r-l := by
      rcases hroomX with h|h
      · have huL := hQl h u hu
        have hvL := hQl h v hv
        by_cases hs : 0≤u.1-v.1
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.1-v.1≤0)]; omega
      · have huR := hQr h u hu
        have hvR := hQr h v hv
        by_cases hs : 0≤u.1-v.1
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.1-v.1≤0)]; omega
    have hy : |u.2-v.2|<t-b := by
      rcases hroomY with h|h
      · have huL := hQb h u hu
        have hvL := hQb h v hv
        by_cases hs : 0≤u.2-v.2
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.2-v.2≤0)]; omega
      · have huR := hQt h u hu
        have hvR := hQt h v hv
        by_cases hs : 0≤u.2-v.2
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.2-v.2≤0)]; omega
    exact ⟨hx.trans_le (le_max_left _ _),hy.trans_le (le_max_right _ _)⟩
  have hQempty : ∀ z,¬Q z := by
    intro z hz
    obtain ⟨j,hj⟩ := (hb z).mpr hz.1.1
    have hji : j≠i := by
      intro he
      exact hz.1.2 (he ▸ hj)
    have hwhole : ∀ w∈tiles j,Q w := by
      intro w hw
      have hr := ht j z hj w hw
      induction hr with
      | refl => exact hz
      | @tail u v _ e ih =>
        exact hclose u (ih e.1) v
          ⟨(hb v).mp ⟨j,e.2.1⟩,
            fun hvi => (Finset.disjoint_left.mp (hd j i hji)) e.2.1 hvi⟩ e.2.2
    obtain ⟨u,hu,v,hv,hs⟩ := hspan j
    have h := hsmall u v (hwhole u hu) (hwhole v hv)
    omega
  refine ⟨q,hGq,?_⟩
  intro z hz
  by_contra! hn
  exact hQempty z ⟨hz,hn⟩

end GridCut

#print axioms GridCut.complement_connected_of_box

namespace GridCut

/-- Derive actual bounding extrema, exterior room, and common maximum-span
witness automatically from narrow/common-span invariants. -/
theorem complement_from_invariants {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell) (i : Fin p)
    (hcard : ∀ j,(tiles j).card=p) (ht : ∀ j,Connected (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hn : Narrow tiles) (hc : CommonSpan tiles) :
    ∃ q,Complement p (tiles i) q ∧
      ∀ z,Complement p (tiles i) z→Walk (Complement p (tiles i)) q z := by
  classical
  have hNe : (tiles i).Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hp)
  obtain ⟨a,ha⟩ := hNe
  let X := (tiles i).image Prod.fst
  let Y := (tiles i).image Prod.snd
  have hX : X.Nonempty := ⟨a.1,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  have hY : Y.Nonempty := ⟨a.2,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  let l := X.min' hX
  let r := X.max' hX
  let b := Y.min' hY
  let t := Y.max' hY
  obtain ⟨xl,hxl,hl⟩ := Finset.mem_image.mp (Finset.min'_mem X hX)
  obtain ⟨xr,hxr,hr⟩ := Finset.mem_image.mp (Finset.max'_mem X hX)
  obtain ⟨yb,hyb,hb'⟩ := Finset.mem_image.mp (Finset.min'_mem Y hY)
  obtain ⟨yt,hyt,ht'⟩ := Finset.mem_image.mp (Finset.max'_mem Y hY)
  change xl.1=l at hl
  change xr.1=r at hr
  change yb.2=b at hb'
  change yt.2=t at ht'
  have hbox : ∀ z∈tiles i,l≤z.1 ∧ z.1≤r ∧ b≤z.2 ∧ z.2≤t := by
    intro z hz
    have hx : z.1∈X := Finset.mem_image.mpr ⟨z,hz,rfl⟩
    have hy : z.2∈Y := Finset.mem_image.mpr ⟨z,hz,rfl⟩
    exact ⟨Finset.min'_le X _ hx,Finset.le_max' X _ hx,
      Finset.min'_le Y _ hy,Finset.le_max' Y _ hy⟩
  have hbl := (hb xl).mp ⟨i,hxl⟩
  have hbr := (hb xr).mp ⟨i,hxr⟩
  have hbb := (hb yb).mp ⟨i,hyb⟩
  have hbt := (hb yt).mp ⟨i,hyt⟩
  unfold Board at hbl hbr hbb hbt
  have hLR : r-l<(p:ℤ)-1 := by
    have h := (hn i xr hxr xl hxl).1
    rw [hr,hl] at h
    exact (le_abs_self _).trans_lt h
  have hBT : t-b<(p:ℤ)-1 := by
    have h := (hn i yt hyt yb hyb).2
    rw [ht',hb'] at h
    exact (le_abs_self _).trans_lt h
  have hroomX : 0<l∨r+1<(p:ℤ) := by omega
  have hroomY : 0<b∨t+1<(p:ℤ) := by omega
  have hpair : ∃ u∈tiles i,∃ v∈tiles i,max (r-l) (t-b)≤PairSpan u v := by
    by_cases h : r-l≤t-b
    · refine ⟨yt,hyt,yb,hyb,?_⟩
      rw [max_eq_right h]
      unfold PairSpan
      rw [ht',hb']
      exact (le_abs_self _).trans (le_max_right _ _)
    · refine ⟨xr,hxr,xl,hxl,?_⟩
      rw [max_eq_left (by omega : t-b≤r-l)]
      unfold PairSpan
      rw [hr,hl]
      exact (le_abs_self _).trans (le_max_left _ _)
  obtain ⟨u,hu,v,hv,huv⟩ := hpair
  have hspan : ∀ j,∃ c∈tiles j,∃ d∈tiles j,
      max (r-l) (t-b)≤|c.1-d.1| ∨ max (r-l) (t-b)≤|c.2-d.2| := by
    intro j
    obtain ⟨c,hc',d,hd',he⟩ := hc i j u hu v hv
    have h := huv
    rw [he] at h
    unfold PairSpan at h
    exact ⟨c,hc',d,hd',le_max_iff.mp h⟩
  exact complement_connected_of_box hp tiles i ht hd hb l r b t hroomX hroomY hbox hspan

/-- Complete nonbar complement connectivity on the actual congruent tiling
hypotheses. Nonempty complement and every pair joined in that complement. -/
theorem complement_connected_congruent {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ j,(tiles j).card=p) (ht : ∀ j,Connected (tiles j))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i : Fin p) :
    (∃ q,Complement p (tiles i) q) ∧
      (∀ a b,Complement p (tiles i) a→Complement p (tiles i) b→
        Walk (Complement p (tiles i)) a b) := by
  obtain ⟨q,hq,hw⟩ := complement_from_invariants hp tiles i hcard ht hd hb
    (narrow_of_nonstraight tiles hcard ht hb (nonstraight_all tiles hcong hns))
    (common_span_of_congruent tiles hcong)
  exact ⟨⟨q,hq⟩,fun a b ha hb' => (walk_symm (hw a ha)).trans (hw b hb')⟩

end GridCut

#print axioms GridCut.complement_connected_congruent

-- Complete nonbar complement connectivity via bbox-outside paths and a sealed Q;
-- combined strict pinned Lean4.33.1/Mathlib direct stdin exit0,
-- all printed axioms [propext, Classical.choice, Quot.sound].

-- Append after prime-gridcut-four-wall-transport-verified-dec24.lean and
-- prime-gridcut-complement-connected-verified-dec24.lean. Add import Mathlib.Data.Fintype.Card at top.

namespace GridCut

def Contact {p : ℕ} (tiles : Fin p→Finset Cell) (i j : Fin p) : Prop :=
  i≠j ∧ ∃ a∈tiles i,∃ b∈tiles j,Adj a b

def AvoidContact {p : ℕ} (tiles : Fin p→Finset Cell) (i j k : Fin p) : Prop :=
  j≠i ∧ k≠i ∧ Contact tiles j k

theorem contact_symm {p : ℕ} {tiles : Fin p→Finset Cell} {i j : Fin p}
    (h : Contact tiles i j) : Contact tiles j i := by
  obtain ⟨hne,a,ha,b,hb,hadj⟩ := h
  exact ⟨Ne.symm hne,b,hb,a,ha,adj_reverse hadj⟩

theorem unique_owner {p : ℕ} {tiles : Fin p→Finset Cell}
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    {i j : Fin p} {z : Cell} (hi : z∈tiles i) (hj : z∈tiles j) : i=j := by
  by_contra h
  exact (Finset.disjoint_left.mp (hd i j h)) hi hj

/-- Lift a complement cell walk to a path in the tile contact graph with
the deleted tile omitted. Repeated owners along the cell walk cost no edge. -/
theorem lift_complement_walk {p : ℕ} (tiles : Fin p→Finset Cell) (i : Fin p)
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    {a b : Cell} (hwalk : Walk (Complement p (tiles i)) a b)
    (j k : Fin p) (ha : a∈tiles j) (hk : b∈tiles k) :
    Relation.ReflTransGen (AvoidContact tiles i) j k := by
  have hmap : ∀ w : Cell, Walk (Complement p (tiles i)) a w →
      ∀ k : Fin p,w∈tiles k→Relation.ReflTransGen (AvoidContact tiles i) j k := by
    intro w hr
    induction hr with
    | refl =>
      intro k hk
      have he := unique_owner hd ha hk
      subst k
      exact Relation.ReflTransGen.refl
    | @tail u w _ e ih =>
      intro k hk
      obtain ⟨m,hm⟩ := (hb u).mpr e.1.1
      have hmi : m≠i := by intro h; exact e.1.2 (h ▸ hm)
      have hki : k≠i := by intro h; exact e.2.1.2 (h ▸ hk)
      have hr := ih m hm
      by_cases hmk : m=k
      · exact hmk ▸ hr
      · exact hr.tail ⟨hmi,hki,hmk,u,hm,w,hk,e.2.2⟩
  exact hmap b hwalk k hk

/-- The tile-contact graph of a hypothetical nonbar congruent tiling stays
connected after deleting any single tile. -/
theorem contact_connected_after_delete {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ j,(tiles j).card=p) (ht : ∀ j,Connected (tiles j))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i))
    (i j k : Fin p) (hji : j≠i) (hki : k≠i) :
    Relation.ReflTransGen (AvoidContact tiles i) j k := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [hcard j]; exact hp)
  obtain ⟨b,hb'⟩ := Finset.card_pos.mp (by rw [hcard k]; exact hp)
  have hcomp := (complement_connected_congruent hp tiles hcard ht hcong hd hb hns i).2
  have hac : Complement p (tiles i) a := ⟨(hb a).mp ⟨j,ha⟩,
    fun hai => (Finset.disjoint_left.mp (hd j i hji)) ha hai⟩
  have hbc : Complement p (tiles i) b := ⟨(hb b).mp ⟨k,hb'⟩,
    fun hbi => (Finset.disjoint_left.mp (hd k i hki)) hb' hbi⟩
  exact lift_complement_walk tiles i hd hb (hcomp a b hac hbc) j k ha hb'

theorem first_edge_of_nontrivial_walk {α : Type*} {r : α→α→Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) (hne : a≠b) : ∃ c,r a c := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @tail u w _ e ih =>
    by_cases he : a=u
    · exact ⟨w,he.symm ▸ e⟩
    · exact ih he

theorem exists_distinct_from_two {p : ℕ} (hp : 3≤p) (a b : Fin p) :
    ∃ c : Fin p,c≠a ∧ c≠b := by
  by_contra! hn
  have hs : (Finset.univ : Finset (Fin p))⊆{a,b} := by
    intro c _
    have h := hn c
    simp
    by_cases he : c=a
    · exact Or.inl he
    · exact Or.inr (by by_contra hne; exact hne (h he))
  have hcard := Finset.card_le_card hs
  have hle : ({a,b}:Finset (Fin p)).card≤2 := by
    by_cases h : a=b <;> simp [h]
  rw [Finset.card_univ,Fintype.card_fin] at hcard
  omega

theorem contact_two_neighbors {p : ℕ} (hp : 3≤p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ j,(tiles j).card=p) (ht : ∀ j,Connected (tiles j))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (j : Fin p) :
    ∃ k l : Fin p,k≠l ∧ Contact tiles j k ∧ Contact tiles j l := by
  obtain ⟨i,hij,_⟩ := exists_distinct_from_two hp j j
  obtain ⟨k,hki,hkj⟩ := exists_distinct_from_two hp i j
  have hwalk := contact_connected_after_delete (by omega) tiles hcard ht hcong hd hb hns
    i j k (Ne.symm hij) hki
  obtain ⟨l,hl⟩ := first_edge_of_nontrivial_walk hwalk (Ne.symm hkj)
  obtain ⟨m,hml,hmj⟩ := exists_distinct_from_two hp l j
  have hwalk' := contact_connected_after_delete (by omega) tiles hcard ht hcong hd hb hns
    l j m hl.2.2.1 hml
  obtain ⟨n,hn⟩ := first_edge_of_nontrivial_walk hwalk' (Ne.symm hmj)
  exact ⟨l,n,Ne.symm hn.2.1,hl.2.2,hn.2.2⟩

end GridCut

#print axioms GridCut.contact_connected_after_delete
#print axioms GridCut.contact_two_neighbors

-- Strict Lean4.33.1 replay exit0 standard axioms only.

-- Append after verified all-wall, complement and contact-graph sources.
-- Add imports Mathlib.Data.Fintype.Card and Mathlib.Data.Finset.Union at top.

namespace GridCut


/-- Full complement connectivity from actual tiling + bounding-box room
and common maximal span, without using any Jordan or ray theorem. -/
theorem union_complement_connected_of_box {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell) (R : Finset Cell)
    (ht : ∀ j,Connected (tiles j))
    (hunion : ∀ j, tiles j⊆R ∨ Disjoint (tiles j) R)
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (l r b t : ℤ)
    (hroomX : 0<l ∨ r+1<(p:ℤ))
    (hroomY : 0<b ∨ t+1<(p:ℤ))
    (hbox : ∀ z∈R,l≤z.1 ∧ z.1≤r ∧ b≤z.2 ∧ z.2≤t)
    (hspan : ∀ j,∃ u∈tiles j,∃ v∈tiles j,
      max (r-l) (t-b)≤|u.1-v.1| ∨ max (r-l) (t-b)≤|u.2-v.2|) :
    ∃ q, Complement p R q ∧
      ∀ z,Complement p R z→Walk (Complement p R) q z := by
  let G := Complement p R
  let qx : ℤ := if 0<l then 0 else (p:ℤ)-1
  let qy : ℤ := if 0<b then 0 else (p:ℤ)-1
  let q : Cell := (qx,qy)
  have hqB : Board p q := by
    unfold Board q qx qy
    dsimp
    split_ifs <;> omega
  have hqx : qx<l ∨ r<qx := by unfold qx; split_ifs <;> omega
  have hqy : qy<b ∨ t<qy := by unfold qy; split_ifs <;> omega
  have hG : ∀ z,Board p z→OutsideBox l r b t z→G z := by
    intro z hz ho
    refine ⟨hz,?_⟩
    intro h
    have hh := hbox z h
    unfold OutsideBox at ho
    omega
  have hGq : G q := hG q hqB (by unfold OutsideBox q; dsimp; omega)
  let Q : Cell→Prop := fun z => G z ∧ ¬Walk G q z
  have houtside : ∀ z,Board p z→OutsideBox l r b t z→Walk G q z :=
    outside_box_walk G l r b t qx qy hqB hqx hqy hG
  have hclose : ∀ z,Q z→∀ w,G w→Adj z w→Q w := by
    intro z hz w hw ha
    refine ⟨hw,?_⟩
    intro h
    exact hz.2 (Relation.ReflTransGen.tail h ⟨hw,hz.1,adj_reverse ha⟩)
  have hQbox : ∀ z,Q z→l≤z.1 ∧ z.1≤r ∧ b≤z.2 ∧ z.2≤t := by
    intro z hz
    have hn : ¬OutsideBox l r b t z := fun h => hz.2 (houtside z hz.1.1 h)
    unfold OutsideBox at hn
    omega
  have hstep_out : ∀ z,Q z→∀ w,Board p w→OutsideBox l r b t w→Adj z w→False := by
    intro z hz w hw ho ha
    exact (hclose z hz w (hG w hw ho) ha).2 (houtside w hw ho)
  have hQl : 0<l→∀ z,Q z→l<z.1 := by
    intro hl z hz
    have h := hQbox z hz
    have hB := hz.1.1
    unfold Board at hB
    by_contra! hn
    apply hstep_out z hz (z.1-1,z.2)
    · unfold Board
      dsimp
      omega
    · exact Or.inl (by dsimp; omega)
    · simp [Adj]
  have hQr : r+1<(p:ℤ)→∀ z,Q z→z.1<r := by
    intro hr z hz
    have h := hQbox z hz
    have hB := hz.1.1
    unfold Board at hB
    by_contra! hn
    apply hstep_out z hz (z.1+1,z.2)
    · unfold Board
      dsimp
      omega
    · exact Or.inr (Or.inl (by dsimp; omega))
    · simp [Adj]
  have hQb : 0<b→∀ z,Q z→b<z.2 := by
    intro hb' z hz
    have h := hQbox z hz
    have hB := hz.1.1
    unfold Board at hB
    by_contra! hn
    apply hstep_out z hz (z.1,z.2-1)
    · unfold Board
      dsimp
      omega
    · exact Or.inr (Or.inr (Or.inl (by dsimp; omega)))
    · simp [Adj]
  have hQt : t+1<(p:ℤ)→∀ z,Q z→z.2<t := by
    intro ht' z hz
    have h := hQbox z hz
    have hB := hz.1.1
    unfold Board at hB
    by_contra! hn
    apply hstep_out z hz (z.1,z.2+1)
    · unfold Board
      dsimp
      omega
    · exact Or.inr (Or.inr (Or.inr (by dsimp; omega)))
    · simp [Adj]
  have hsmall (u v : Cell) (hu : Q u) (hv : Q v) :
      |u.1-v.1|<max (r-l) (t-b) ∧ |u.2-v.2|<max (r-l) (t-b) := by
    have huB := hQbox u hu
    have hvB := hQbox v hv
    have hx : |u.1-v.1|<r-l := by
      rcases hroomX with h|h
      · have huL := hQl h u hu
        have hvL := hQl h v hv
        by_cases hs : 0≤u.1-v.1
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.1-v.1≤0)]; omega
      · have huR := hQr h u hu
        have hvR := hQr h v hv
        by_cases hs : 0≤u.1-v.1
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.1-v.1≤0)]; omega
    have hy : |u.2-v.2|<t-b := by
      rcases hroomY with h|h
      · have huL := hQb h u hu
        have hvL := hQb h v hv
        by_cases hs : 0≤u.2-v.2
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.2-v.2≤0)]; omega
      · have huR := hQt h u hu
        have hvR := hQt h v hv
        by_cases hs : 0≤u.2-v.2
        · rw [abs_of_nonneg hs]; omega
        · rw [abs_of_nonpos (by omega : u.2-v.2≤0)]; omega
    exact ⟨hx.trans_le (le_max_left _ _),hy.trans_le (le_max_right _ _)⟩
  have hQempty : ∀ z,¬Q z := by
    intro z hz
    obtain ⟨j,hj⟩ := (hb z).mpr hz.1.1
    have hdisj : Disjoint (tiles j) R := by
      rcases hunion j with hs|hd
      · exact False.elim (hz.1.2 (hs hj))
      · exact hd
    have hwhole : ∀ w∈tiles j,Q w := by
      intro w hw
      have hr := ht j z hj w hw
      induction hr with
      | refl => exact hz
      | @tail u v _ e ih =>
        exact hclose u (ih e.1) v
          ⟨(hb v).mp ⟨j,e.2.1⟩,
            fun hvi => (Finset.disjoint_left.mp hdisj) e.2.1 hvi⟩ e.2.2
    obtain ⟨u,hu,v,hv,hs⟩ := hspan j
    have h := hsmall u v (hwhole u hu) (hwhole v hv)
    omega
  refine ⟨q,hGq,?_⟩
  intro z hz
  by_contra! hn
  exact hQempty z ⟨hz,hn⟩

end GridCut

#print axioms GridCut.union_complement_connected_of_box

namespace GridCut

def Removed {p : ℕ} (tiles : Fin p→Finset Cell) (S : Finset (Fin p)) : Finset Cell :=
  S.biUnion tiles

theorem removed_partition {p : ℕ} (tiles : Fin p→Finset Cell)
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (S : Finset (Fin p)) : ∀ j,tiles j⊆Removed tiles S ∨ Disjoint (tiles j) (Removed tiles S) := by
  intro j
  by_cases hj : j∈S
  · left
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨j,hj,hz⟩
  · right
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨k,hk,hzk⟩ := Finset.mem_biUnion.mp hz'
    have hjk : j≠k := by intro he; exact hj (he.symm ▸ hk)
    exact (Finset.disjoint_left.mp (hd j k hjk)) hz hzk

/-- Any removed cluster of whole tiles whose bbox leaves exterior room
and whose max span is no larger than a single tile's max span has connected
complement. This is a separator obstruction for arbitrary tile subsets. -/
theorem removed_complement_connected {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (ht : ∀ j,Connected (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hc : CommonSpan tiles)
    (S : Finset (Fin p)) (l r b t : ℤ)
    (hroomX : 0<l∨r+1<(p:ℤ))
    (hroomY : 0<b∨t+1<(p:ℤ))
    (hbox : ∀ z∈Removed tiles S,l≤z.1∧z.1≤r∧b≤z.2∧z.2≤t)
    (hM : ∃ i,∃ u∈tiles i,∃ v∈tiles i,max (r-l) (t-b)≤PairSpan u v) :
    (∃ q,Complement p (Removed tiles S) q) ∧
      (∀ a b,Complement p (Removed tiles S) a→Complement p (Removed tiles S) b→
        Walk (Complement p (Removed tiles S)) a b) := by
  obtain ⟨i,u,hu,v,hv,hm⟩ := hM
  have hs : ∀ j,∃ a∈tiles j,∃ c∈tiles j,
      max (r-l) (t-b)≤|a.1-c.1| ∨ max (r-l) (t-b)≤|a.2-c.2| := by
    intro j
    obtain ⟨a,ha,b,hb',he⟩ := hc i j u hu v hv
    have h := hm
    rw [he] at h
    unfold PairSpan at h
    exact ⟨a,ha,b,hb',le_max_iff.mp h⟩
  obtain ⟨q,hq,hw⟩ := union_complement_connected_of_box hp tiles
    (Removed tiles S) ht (removed_partition tiles hd S) hb l r b t hroomX hroomY hbox hs
  exact ⟨⟨q,hq⟩,fun a b ha hb' => (walk_symm (hw a ha)).trans (hw b hb')⟩

def OutsideContact {p : ℕ} (tiles : Fin p→Finset Cell) (S : Finset (Fin p))
    (j k : Fin p) : Prop := j∉S ∧ k∉S ∧ Contact tiles j k

theorem lift_removed_walk {p : ℕ} (tiles : Fin p→Finset Cell) (S : Finset (Fin p))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    {a b : Cell} (hwalk : Walk (Complement p (Removed tiles S)) a b)
    (j k : Fin p) (ha : a∈tiles j) (hk : b∈tiles k) :
    Relation.ReflTransGen (OutsideContact tiles S) j k := by
  have hmap : ∀ w : Cell, Walk (Complement p (Removed tiles S)) a w →
      ∀ k : Fin p,w∈tiles k→Relation.ReflTransGen (OutsideContact tiles S) j k := by
    intro w hr
    induction hr with
    | refl =>
      intro k hk
      have he := unique_owner hd ha hk
      subst k
      exact Relation.ReflTransGen.refl
    | @tail u w _ e ih =>
      intro k hk
      obtain ⟨m,hm⟩ := (hb u).mpr e.1.1
      have hmS : m∉S := by
        intro h
        exact e.1.2 (Finset.mem_biUnion.mpr ⟨m,h,hm⟩)
      have hkS : k∉S := by
        intro h
        exact e.2.1.2 (Finset.mem_biUnion.mpr ⟨k,h,hk⟩)
      have hr := ih m hm
      by_cases hmk : m=k
      · exact hmk ▸ hr
      · exact hr.tail ⟨hmS,hkS,hmk,u,hm,w,hk,e.2.2⟩
  exact hmap b hwalk k hk

/-- Contact graph separator obstruction for an arbitrary subset of removed
tiles, stronger than mere 2-vertex-connectivity. -/
theorem contact_connected_outside_small_union {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ i,(tiles i).card=p) (ht : ∀ j,Connected (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hc : CommonSpan tiles)
    (S : Finset (Fin p)) (l r b t : ℤ)
    (hroomX : 0<l∨r+1<(p:ℤ))
    (hroomY : 0<b∨t+1<(p:ℤ))
    (hbox : ∀ z∈Removed tiles S,l≤z.1∧z.1≤r∧b≤z.2∧z.2≤t)
    (hM : ∃ i,∃ u∈tiles i,∃ v∈tiles i,max (r-l) (t-b)≤PairSpan u v)
    (j k : Fin p) (hj : j∉S) (hk : k∉S) :
    Relation.ReflTransGen (OutsideContact tiles S) j k := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [hcard j]; exact hp)
  obtain ⟨b',hb'⟩ := Finset.card_pos.mp (by rw [hcard k]; exact hp)
  have hcomp := (removed_complement_connected hp tiles ht hd hb hc S l r b t
    hroomX hroomY hbox hM).2
  have hac : Complement p (Removed tiles S) a := by
    refine ⟨(hb a).mp ⟨j,ha⟩,?_⟩
    intro hr
    obtain ⟨m,hm,ham⟩ := Finset.mem_biUnion.mp hr
    exact hj ((unique_owner hd ha ham).symm ▸ hm)
  have hbc : Complement p (Removed tiles S) b' := by
    refine ⟨(hb b').mp ⟨k,hb'⟩,?_⟩
    intro hr
    obtain ⟨m,hm,hbm⟩ := Finset.mem_biUnion.mp hr
    exact hk ((unique_owner hd hb' hbm).symm ▸ hm)
  exact lift_removed_walk tiles S hd hb (hcomp a b' hac hbc) j k ha hb'

end GridCut

#print axioms GridCut.removed_complement_connected
#print axioms GridCut.contact_connected_outside_small_union

-- Strict pinned Lean4.33.1/Mathlib direct stdin exit0, standard axioms only.

-- Append after full GridCut all-wall and complement sources.

namespace GridCut

/-- North-step horizontal ray invariance also follows if the east neighbor
of the old point is absent from the walk. -/
theorem H_north_east (z a b : Cell) (ha : Adj a b)
    (h1 : a.1 ≠ z.1+1 ∨ a.2 ≠ z.2)
    (h2 : b.1 ≠ z.1+1 ∨ b.2 ≠ z.2) :
    H z (a,b) = H (z.1,z.2+1) (a,b) := by
  rcases adj_cases a b ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · unfold H
    simp only [hx]
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega
  · unfold H
    simp only [hy]
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega

theorem chain_H_north_east {a b : Cell} (C : Chain a b) (z : Cell)
    (h : Avoid C (z.1+1,z.2)) :
    prodRay (H z) C.edges=prodRay (H (z.1,z.2+1)) C.edges := by
  apply prodRay_congr
  intro e he
  obtain ⟨h1,h2⟩ := h e he
  apply H_north_east z e.1 e.2 (C.valid e he)
  · by_contra! hn
    exact h1 (Prod.ext hn.1 hn.2)
  · by_contra! hn
    exact h2 (Prod.ext hn.1 hn.2)

def diagMarkV (a z : Cell) : Bool := decide (z.2=a.2+1 ∧ z.1≤a.1)
def diagMarkH (a z : Cell) : Bool := decide (z.1=a.1 ∧ a.2+1≤z.2)

def diagV {a c : Cell} (C : Chain a c) (z : Cell) : ℤ :=
  prodRay (V z) C.edges * sig (diagMarkV a z)
def diagH {a c : Cell} (C : Chain a c) (z : Cell) : ℤ :=
  prodRay (H z) C.edges * sig (diagMarkH a z)

theorem diag_endpoint (a z : Cell) :
    (sig (Quad z a)*sig (Quad z (a.1+1,a.2+1))) *
      (sig (diagMarkV a z)*sig (diagMarkH a z))=1 := by
  unfold Quad diagMarkV diagMarkH sig
  simp only [decide_eq_true_eq]
  split_ifs <;> norm_num at * <;> omega

theorem diag_eq {a : Cell} (C : Chain a (a.1+1,a.2+1)) (z : Cell) :
    diagV C z=diagH C z := by
  have hp := prod_cut_identity C.edges z C.valid
  rw [C.telescoping] at hp
  have he : diagV C z*diagH C z=1 := by
    unfold diagV diagH
    rw [mul_mul_mul_comm,hp]
    exact diag_endpoint a z
  have hs : diagV C z*diagV C z=1 := by
    unfold diagV
    rw [mul_mul_mul_comm,prodRay_square,sig_sq,mul_one]
  calc
    _ = diagV C z*(diagV C z*diagH C z) := by rw [he,mul_one]
    _ = (diagV C z*diagV C z)*diagH C z := by rw [mul_assoc]
    _ = _ := by rw [hs,one_mul]

theorem diag_east {a : Cell} (C : Chain a (a.1+1,a.2+1)) (z : Cell)
    (hw : Avoid C (z.1+1,z.2)) (hne : (z.1+1,z.2)≠(a.1+1,a.2+1)) :
    diagV C z=diagV C (z.1+1,z.2) := by
  unfold diagV
  rw [chain_V_east C z hw]
  have he : diagMarkV a z = diagMarkV a (z.1+1,z.2) := by
    have hn : z.1+1≠a.1+1 ∨ z.2≠a.2+1 := by
      by_contra! h
      exact hne (Prod.ext h.1 h.2)
    unfold diagMarkV
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega
  rw [he]

theorem diag_north {a : Cell} (C : Chain a (a.1+1,a.2+1)) (z : Cell)
    (hz : Avoid C z) (hne : z≠a) :
    diagV C z=diagV C (z.1,z.2+1) := by
  rw [diag_eq,diag_eq]
  unfold diagH
  rw [chain_H_north C z hz]
  have he : diagMarkH a z=diagMarkH a (z.1,z.2+1) := by
    have hn : z.1≠a.1∨z.2≠a.2 := by
      by_contra! h
      exact hne (Prod.ext h.1 h.2)
    unfold diagMarkH
    apply bool_eq_of_true_iff
    simp only [decide_eq_true_eq]
    omega
  rw [he]

theorem diag_step {a : Cell} (C : Chain a (a.1+1,a.2+1)) (z w : Cell)
    (hadj : Adj z w) (hz : Avoid C z) (hw : Avoid C w)
    (hza : z≠a) (hwa : w≠a)
    (hzc : z≠(a.1+1,a.2+1)) (hwc : w≠(a.1+1,a.2+1)) :
    diagV C z=diagV C w := by
  rcases adj_cases z w hadj with ⟨hx,hy|hy⟩|⟨hy,hx|hx⟩
  · have he : w=(z.1,z.2+1) := Prod.ext hx.symm hy.symm
    exact he ▸ diag_north C z hz hza
  · have he : z=(w.1,w.2+1) := Prod.ext hx hy.symm
    exact he ▸ (diag_north C w hw hwa).symm
  · have he : w=(z.1+1,z.2) := Prod.ext hx.symm hy.symm
    exact he ▸ diag_east C z (he ▸ hw) (he ▸ hwc)
  · have he : z=(w.1+1,w.2) := Prod.ext hx.symm hy
    exact he ▸ (diag_east C w (he ▸ hz) (he ▸ hzc)).symm

/-- In a grid, a connected set with a connected complement cannot occupy
two diagonal cells of a 2×2 square while missing the opposite pair. -/
theorem no_diagonal_pinch {P : Finset Cell} (hP : Connected P)
    (a : Cell) (ha : a∈P) (hc : (a.1+1,a.2+1)∈P)
    (hb : (a.1+1,a.2)∉P) (_hd : (a.1,a.2+1)∉P)
    (hw : Walk (fun z=>z∉P) (a.1+1,a.2) (a.1,a.2+1)) : False := by
  obtain ⟨C,hC⟩ := chain_of_walk (hP a ha (a.1+1,a.2+1) hc)
  have hav (z : Cell) (hz : z∉P) : Avoid C z := by
    intro e he
    exact ⟨fun h => hz (h ▸ (hC e he).1),fun h => hz (h ▸ (hC e he).2)⟩
  have hinv : ∀ w : Cell, Walk (fun z=>z∉P) (a.1+1,a.2) w →
      diagV C (a.1+1,a.2)=diagV C w := by
    intro w hr
    induction hr with
    | refl => rfl
    | @tail u v _ e ih =>
      exact ih.trans (diag_step C u v e.2.2 (hav u e.1) (hav v e.2.1)
        (fun h=>e.1 (h.symm ▸ ha)) (fun h=>e.2.1 (h.symm ▸ ha))
        (fun h=>e.1 (h.symm ▸ hc)) (fun h=>e.2.1 (h.symm ▸ hc)))
  have hdiag := hinv (a.1,a.2+1) hw
  have hV := chain_V_east C a (hav (a.1+1,a.2) hb)
  have hH := chain_H_north_east C a (hav (a.1+1,a.2) hb)
  have hraw (z : Cell) (h1 : Quad z a=false)
      (h2 : Quad z (a.1+1,a.2+1)=false) :
      prodRay (V z) C.edges=prodRay (H z) C.edges := by
    have h := prod_cut_identity C.edges z C.valid
    rw [C.telescoping,h1,h2] at h
    change prodRay (V z) C.edges * prodRay (H z) C.edges=1 at h
    calc
      _ = prodRay (V z) C.edges *
          (prodRay (V z) C.edges * prodRay (H z) C.edges) := by rw [h,mul_one]
      _ = (prodRay (V z) C.edges * prodRay (V z) C.edges) *
          prodRay (H z) C.edges := by rw [mul_assoc]
      _ = _ := by rw [prodRay_square,one_mul]
  have hraw_a : prodRay (V a) C.edges=prodRay (H a) C.edges := by
    apply hraw a <;> simp [Quad]
  have hraw_d : prodRay (V (a.1,a.2+1)) C.edges=
      prodRay (H (a.1,a.2+1)) C.edges := by
    apply hraw (a.1,a.2+1) <;> simp [Quad]
  have hraw_bd : prodRay (V (a.1+1,a.2)) C.edges=
      prodRay (V (a.1,a.2+1)) C.edges :=
    hV.symm.trans (hraw_a.trans (hH.trans hraw_d.symm))
  have hmarkb : diagMarkV a (a.1+1,a.2)=false := by simp [diagMarkV]
  have hmarkd : diagMarkV a (a.1,a.2+1)=true := by simp [diagMarkV]
  unfold diagV at hdiag
  rw [hmarkb,hmarkd,hraw_bd] at hdiag
  simp [sig] at hdiag
  have hzero : prodRay (V (a.1,a.2+1)) C.edges=0 := by omega
  have hsq := prodRay_square (V (a.1,a.2+1)) C.edges
  rw [hzero] at hsq
  norm_num at hsq

end GridCut

#print axioms GridCut.no_diagonal_pinch

namespace GridCut

theorem walk_mono {P Q : Cell→Prop} (hPQ : ∀ z,P z→Q z)
    {a b : Cell} (h : Walk P a b) : Walk Q a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ e ih => exact Relation.ReflTransGen.tail ih ⟨hPQ u e.1,hPQ v e.2.1,e.2.2⟩

theorem walk_map {P Q : Cell→Prop} (f : Cell→Cell)
    (hPQ : ∀ z,P z→Q (f z)) (hAdj : ∀ u v,Adj u v→Adj (f u) (f v))
    {a b : Cell} (h : Walk P a b) : Walk Q (f a) (f b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ e ih =>
    exact Relation.ReflTransGen.tail ih ⟨hPQ u e.1,hPQ v e.2.1,hAdj u v e.2.2⟩

theorem no_diagonal_pinch_NE_congruent {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ j,(tiles j).card=p) (ht : ∀ j,Connected (tiles j))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hdisj : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hcover : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i : Fin p) (a : Cell)
    (ha : a∈tiles i) (hc : (a.1+1,a.2+1)∈tiles i)
    (hb : (a.1+1,a.2)∉tiles i) (hd : (a.1,a.2+1)∉tiles i) : False := by
  have hcomp := (complement_connected_congruent hp tiles hcard ht hcong hdisj hcover hns i).2
  have hBa := (hcover a).mp ⟨i,ha⟩
  have hBc := (hcover (a.1+1,a.2+1)).mp ⟨i,hc⟩
  have hBb : Board p (a.1+1,a.2) := by unfold Board at *; dsimp at *; omega
  have hBd : Board p (a.1,a.2+1) := by unfold Board at *; dsimp at *; omega
  exact no_diagonal_pinch (ht i) a ha hc hb hd
    (walk_mono (fun _ h => h.2) (hcomp _ _ ⟨hBb,hb⟩ ⟨hBd,hd⟩))

theorem no_diagonal_pinch_NW_congruent {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ j,(tiles j).card=p) (ht : ∀ j,Connected (tiles j))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hdisj : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hcover : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i : Fin p) (a : Cell)
    (ha : a∉tiles i) (hc : (a.1+1,a.2+1)∉tiles i)
    (hb : (a.1+1,a.2)∈tiles i) (hd : (a.1,a.2+1)∈tiles i) : False := by
  have hcomp := (complement_connected_congruent hp tiles hcard ht hcong hdisj hcover hns i).2
  have hBb := (hcover (a.1+1,a.2)).mp ⟨i,hb⟩
  have hBd := (hcover (a.1,a.2+1)).mp ⟨i,hd⟩
  have hBa : Board p a := by unfold Board at *; dsimp at *; omega
  have hBc : Board p (a.1+1,a.2+1) := by unfold Board at *; dsimp at *; omega
  let f := BMove p false true false
  let T := Moved tiles false true false i
  let o := f (a.1+1,a.2)
  have ho : o∈T := (moved_mem_iff tiles false true false i _).mpr hb
  have hne : f (a.1,a.2+1)=(o.1+1,o.2+1) := by
    apply Prod.ext
    · simp [f,o,BMove,Flip,Coord]
      omega
    · simp [f,o,BMove,Flip,Coord]
  have hse : f a=(o.1+1,o.2) := by
    apply Prod.ext
    · simp [f,o,BMove,Flip,Coord]
      omega
    · simp [f,o,BMove,Flip,Coord]
  have hnw : f (a.1+1,a.2+1)=(o.1,o.2+1) := by rfl
  have hne' : (o.1+1,o.2+1)∈T := hne ▸ (moved_mem_iff tiles false true false i _).mpr hd
  have hse' : (o.1+1,o.2)∉T := by
    rw [← hse]
    exact fun h => ha ((moved_mem_iff tiles false true false i _).mp h)
  have hnw' : (o.1,o.2+1)∉T := by
    rw [← hnw]
    exact fun h => hc ((moved_mem_iff tiles false true false i _).mp h)
  have hw := walk_map (P:=Complement p (tiles i)) (Q:=fun z=>z∉T) f
    (fun z (h : Complement p (tiles i) z) (h' : f z∈T) =>
      h.2 ((moved_mem_iff tiles false true false i z).mp h'))
    (fun u v h => (BMove_adj p false true false u v).mpr h)
    (hcomp _ _ ⟨hBa,ha⟩ ⟨hBc,hc⟩)
  rw [hse,hnw] at hw
  exact no_diagonal_pinch (moved_connected tiles ht false true false i)
    o ho hne' hse' hnw' hw

end GridCut

#print axioms GridCut.no_diagonal_pinch_NE_congruent
#print axioms GridCut.no_diagonal_pinch_NW_congruent

-- Both actual tiling diagonal patterns and general core, strict pinned Lean4.33.1 direct stdin exit0 standard axioms only.


namespace PrimeGeneralBoundaryDual
open scoped BigOperators
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard

def cornerPoint (p : ℕ) (c : Bool×Bool) : Cell := (Level p c.1,Level p c.2)

theorem corner_inside {p : ℕ} (hp : 0<p) (c : Bool×Bool) :
    Board p (cornerPoint p c) := by
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> simp [Board,cornerPoint,Level] <;> omega

/-- Exact dual for arbitrary side weights, cell potentials, and separate
corner charges. The local certificate may be checked on residue phases,
or on actual placements. No optimization algorithm is trusted. -/
theorem boundary_dual {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hd : ∀i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃i,z∈tiles i)↔Board p z)
    (D a : ℤ) (α : Fin 4→ℤ) (β : Cell→ℤ) (κ : Bool×Bool→ℤ)
    (hloc : ∀ i, D*(∑ s:Fin 4,α s*(wallLen tiles i s:ℤ))≤
      a+(∑ z∈tiles i,β z)+(∑ c:Bool×Bool,if cornerPoint p c∈tiles i then κ c else 0)) :
    D*(p:ℤ)*(∑s:Fin 4,α s)≤a*(p:ℤ)+(∑z∈board p,β z)+(∑c:Bool×Bool,κ c) := by
  classical
  have hdisj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint tiles := by
    intro i _ j _ hij
    exact hd i j hij
  have hu : (Finset.univ : Finset (Fin p)).biUnion tiles=board p := by
    ext z
    rw [board_mem]
    change z∈(Finset.univ : Finset (Fin p)).biUnion tiles↔Board p z
    rw [←hb]
    simp
  have hβ : (∑ i:Fin p,∑z∈tiles i,β z)=∑z∈board p,β z := by
    rw [←Finset.sum_biUnion hdisj,hu]
  have hα (s:Fin 4) : (∑ i:Fin p,(wallLen tiles i s:ℤ))=(p:ℤ) := by
    exact_mod_cast (show (∑ i:Fin p,wallLen tiles i s)=p by
      unfold wallLen
      rw [wall_card_partition tiles _ hd (fun z hz=>(hb z).mpr (wall_inside p hp s z hz)),wall_card])
  have hαsum : (∑ i:Fin p,∑s:Fin 4,α s*(wallLen tiles i s:ℤ))=(p:ℤ)*(∑s:Fin 4,α s) := by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,hα]
    rw [mul_comm,Finset.sum_mul]
  have hκ (c:Bool×Bool) :
      (∑ i:Fin p,if cornerPoint p c∈tiles i then κ c else 0)=κ c := by
    obtain ⟨i,hi⟩ := (hb (cornerPoint p c)).mpr (corner_inside hp c)
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      have hnot : cornerPoint p c∉tiles j := fun h=>Finset.disjoint_left.mp (hd j i hj) h hi
      simp [hnot]
    · simp
  have hκsum : (∑ i:Fin p,∑ c:Bool×Bool,if cornerPoint p c∈tiles i then κ c else 0)=∑c:Bool×Bool,κ c := by
    rw [Finset.sum_comm]
    simp_rw [hκ]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) (fun i _ => hloc i)
  rw [←Finset.mul_sum,hαsum,Finset.sum_add_distrib,Finset.sum_add_distrib,hβ,hκsum] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  nlinarith

end PrimeGeneralBoundaryDual
#print axioms PrimeGeneralBoundaryDual.boundary_dual

-- Append after verified all-wall GridCut, complement, and no-diagonal-pinch sources.
namespace GridCut

def Occupied (P : Finset Cell) (z : Cell) : Bool := decide (z∈P)

def RingActive (sw se ne nw : Bool) (d : Fin 4) : Bool :=
  if d.val=0 then (se != ne)
  else if d.val=1 then (ne != nw)
  else if d.val=2 then (nw != sw)
  else (sw != se)

def RingOK (sw se ne nw : Bool) : Prop :=
  ¬(sw=true ∧ se=false ∧ ne=true ∧ nw=false) ∧
  ¬(sw=false ∧ se=true ∧ ne=false ∧ nw=true)

/-- A cyclic four-bit word without alternating occupancy has zero or
exactly two transitions. Directions are east,north,west,south. -/
theorem ring_degree : ∀ sw se ne nw : Bool,
    RingOK sw se ne nw →
      ((Finset.univ : Finset (Fin 4)).filter
        (fun d => RingActive sw se ne nw d=true)).card=0 ∨
      ((Finset.univ : Finset (Fin 4)).filter
        (fun d => RingActive sw se ne nw d=true)).card=2 := by
  unfold RingOK
  decide

def DirPoint (z : Cell) (d : Fin 4) : Cell :=
  if d.val=0 then (z.1+1,z.2)
  else if d.val=1 then (z.1,z.2+1)
  else if d.val=2 then (z.1-1,z.2)
  else (z.1,z.2-1)

theorem dirPoint_injective (z : Cell) : Function.Injective (DirPoint z) := by
  intro a b h
  apply Fin.ext
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have ha := a.isLt
  have hb := b.isLt
  unfold DirPoint at h1 h2
  split_ifs at h1 h2 <;> omega

def Active (P : Finset Cell) (z : Cell) (d : Fin 4) : Bool :=
  RingActive
    (Occupied P (z.1-1,z.2-1))
    (Occupied P (z.1,z.2-1))
    (Occupied P z)
    (Occupied P (z.1-1,z.2)) d

def SeamNeighbors (P : Finset Cell) (z : Cell) : Finset Cell :=
  ((Finset.univ : Finset (Fin 4)).filter (fun d=>Active P z d=true)).image (DirPoint z)

theorem seam_neighbor_degree (P : Finset Cell) (z : Cell)
    (h : RingOK (Occupied P (z.1-1,z.2-1)) (Occupied P (z.1,z.2-1))
      (Occupied P z) (Occupied P (z.1-1,z.2))) :
    (SeamNeighbors P z).card=0 ∨ (SeamNeighbors P z).card=2 := by
  unfold SeamNeighbors
  rw [Finset.card_image_of_injective _ (dirPoint_injective z)]
  exact ring_degree _ _ _ _ h

theorem tiling_ring_OK {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ j,(tiles j).card=p) (ht : ∀ j,Connected (tiles j))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hdisj : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hcover : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i : Fin p) (z : Cell) :
    RingOK (Occupied (tiles i) (z.1-1,z.2-1)) (Occupied (tiles i) (z.1,z.2-1))
      (Occupied (tiles i) z) (Occupied (tiles i) (z.1-1,z.2)) := by
  let a : Cell := (z.1-1,z.2-1)
  have hne : (a.1+1,a.2+1)=z := by apply Prod.ext <;> dsimp [a] <;> omega
  have hse : (a.1+1,a.2)=(z.1,z.2-1) := by
    apply Prod.ext
    · dsimp [a]; omega
    · rfl
  have hnw : (a.1,a.2+1)=(z.1-1,z.2) := by
    apply Prod.ext
    · rfl
    · dsimp [a]; omega
  unfold RingOK Occupied
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · intro h
    exact no_diagonal_pinch_NE_congruent hp tiles hcard ht hcong hdisj hcover hns i a
      h.1 (hne ▸ h.2.2.1) (hse ▸ h.2.1) (hnw ▸ h.2.2.2)
  · intro h
    exact no_diagonal_pinch_NW_congruent hp tiles hcard ht hcong hdisj hcover hns i a
      h.1 (hne ▸ h.2.2.1) (hse ▸ h.2.1) (hnw ▸ h.2.2.2)

theorem tiling_seam_degree {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ j,(tiles j).card=p) (ht : ∀ j,Connected (tiles j))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hdisj : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hcover : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i : Fin p) (z : Cell) :
    (SeamNeighbors (tiles i) z).card=0 ∨ (SeamNeighbors (tiles i) z).card=2 :=
  seam_neighbor_degree (tiles i) z
    (tiling_ring_OK hp tiles hcard ht hcong hdisj hcover hns i z)

end GridCut

#print axioms GridCut.ring_degree
#print axioms GridCut.tiling_seam_degree

-- Strict pinned Lean4.33.1 exit0 standard axioms only.

-- Append after full GridCut topology, complement, diagonal pinch and seam degree sources.

namespace GridCut

/-- The unique unoriented seam crossing the east-west cell adjacency. -/
def CrossE (z : Cell) (e : Edge) : Bool := decide (
    e.1.1=z.1+1 ∧ e.2.1=z.1+1 ∧
    ((e.1.2=z.2 ∧ e.2.2=z.2+1) ∨ (e.2.2=z.2 ∧ e.1.2=z.2+1)))

/-- The unique unoriented seam crossing the north-south cell adjacency. -/
def CrossN (z : Cell) (e : Edge) : Bool := decide (
    e.1.2=z.2+1 ∧ e.2.2=z.2+1 ∧
    ((e.1.1=z.1 ∧ e.2.1=z.1+1) ∨ (e.2.1=z.1 ∧ e.1.1=z.1+1)))

theorem edge_east_toggle (z a b : Cell) (ha : Adj a b) :
    sig (V (z.1,z.2+1) (a,b)) * sig (V (z.1+1,z.2+1) (a,b)) =
      sig (CrossE z (a,b)) := by
  rcases adj_cases a b ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · unfold V CrossE sig
    simp only [hx,decide_eq_true_eq]
    split_ifs <;> norm_num at * <;> omega
  · unfold V CrossE sig
    simp only [hy,decide_eq_true_eq]
    split_ifs <;> norm_num at * <;> omega

theorem edge_north_toggle (z a b : Cell) (ha : Adj a b) :
    sig (H (z.1,z.2+1) (a,b)) * sig (H (z.1,z.2+1+1) (a,b)) =
      sig (CrossN z (a,b)) := by
  rcases adj_cases a b ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · unfold H CrossN sig
    simp only [hx,decide_eq_true_eq]
    split_ifs <;> norm_num at * <;> omega
  · unfold H CrossN sig
    simp only [hy,decide_eq_true_eq]
    split_ifs <;> norm_num at * <;> omega

theorem list_east_toggle (z : Cell) (l : List Edge) (ha : ∀e∈l,Adj e.1 e.2) :
    prodRay (V (z.1,z.2+1)) l * prodRay (V (z.1+1,z.2+1)) l =
      prodRay (CrossE z) l := by
  induction l with
  | nil => simp [prodRay]
  | cons e l ih =>
    have he := edge_east_toggle z e.1 e.2 (ha e (by simp))
    have ht := ih (fun e he => ha e (by simp [he]))
    simp only [prodRay,List.map_cons,List.prod_cons] at *
    rw [mul_mul_mul_comm,he,ht]

theorem list_north_toggle (z : Cell) (l : List Edge) (ha : ∀e∈l,Adj e.1 e.2) :
    prodRay (H (z.1,z.2+1)) l * prodRay (H (z.1,z.2+1+1)) l =
      prodRay (CrossN z) l := by
  induction l with
  | nil => simp [prodRay]
  | cons e l ih =>
    have he := edge_north_toggle z e.1 e.2 (ha e (by simp))
    have ht := ih (fun e he => ha e (by simp [he]))
    simp only [prodRay,List.map_cons,List.prod_cons] at *
    rw [mul_mul_mul_comm,he,ht]

def cellRay {a : Cell} (C : Chain a a) (z : Cell) : ℤ :=
  prodRay (V (z.1,z.2+1)) C.edges

theorem cellRay_square {a : Cell} (C : Chain a a) (z : Cell) :
    cellRay C z * cellRay C z=1 := prodRay_square _ _

theorem east_toggle {a : Cell} (C : Chain a a) (z : Cell) :
    cellRay C z*cellRay C (z.1+1,z.2)=prodRay (CrossE z) C.edges :=
  list_east_toggle z C.edges C.valid

theorem north_toggle {a : Cell} (C : Chain a a) (z : Cell) :
    cellRay C z*cellRay C (z.1,z.2+1)=prodRay (CrossN z) C.edges := by
  unfold cellRay
  rw [closed_ray_eq,closed_ray_eq]
  exact list_north_toggle z C.edges C.valid

/-- Edges of C are actual boundary seams: their two incident cells have
opposite occupancy. This relation includes both orientations of each seam. -/
def SeamEdgeList (P : Finset Cell) (l : List Edge) : Prop :=
  ∀ e∈l,
    (∀ z, CrossE z e=true → Occupied P z≠Occupied P (z.1+1,z.2)) ∧
    (∀ z, CrossN z e=true → Occupied P z≠Occupied P (z.1,z.2+1))

theorem sign_eq_of_prod_one {x y : ℤ} (hs : x*x=1) (hp : x*y=1) : x=y := by
  calc
    _ = x*(x*y) := by rw [hp,mul_one]
    _ = (x*x)*y := by rw [mul_assoc]
    _ = _ := by rw [hs,one_mul]

theorem ray_east_same {a : Cell} (C : Chain a a) (P : Finset Cell)
    (hseam : SeamEdgeList P C.edges) (z : Cell)
    (hs : Occupied P z=Occupied P (z.1+1,z.2)) :
    cellRay C z=cellRay C (z.1+1,z.2) := by
  have h0 : prodRay (CrossE z) C.edges=1 := by
    apply prodRay_one
    intro e he
    cases h : CrossE z e
    · rfl
    · exact False.elim ((hseam e he).1 z h hs)
  exact sign_eq_of_prod_one (cellRay_square C z) ((east_toggle C z).trans h0)

theorem ray_north_same {a : Cell} (C : Chain a a) (P : Finset Cell)
    (hseam : SeamEdgeList P C.edges) (z : Cell)
    (hs : Occupied P z=Occupied P (z.1,z.2+1)) :
    cellRay C z=cellRay C (z.1,z.2+1) := by
  have h0 : prodRay (CrossN z) C.edges=1 := by
    apply prodRay_one
    intro e he
    cases h : CrossN z e
    · rfl
    · exact False.elim ((hseam e he).2 z h hs)
  exact sign_eq_of_prod_one (cellRay_square C z) ((north_toggle C z).trans h0)

theorem ray_adj_same {a : Cell} (C : Chain a a) (P : Finset Cell)
    (hseam : SeamEdgeList P C.edges) (z w : Cell) (ha : Adj z w)
    (hs : Occupied P z=Occupied P w) : cellRay C z=cellRay C w := by
  rcases adj_cases z w ha with ⟨hx,hy|hy⟩|⟨hy,hx|hx⟩
  · have he : w=(z.1,z.2+1) := Prod.ext hx.symm hy.symm
    exact he ▸ ray_north_same C P hseam z (he ▸ hs)
  · have he : z=(w.1,w.2+1) := Prod.ext hx hy.symm
    exact he ▸ (ray_north_same C P hseam w (he ▸ hs.symm)).symm
  · have he : w=(z.1+1,z.2) := Prod.ext hx.symm hy.symm
    exact he ▸ ray_east_same C P hseam z (he ▸ hs)
  · have he : z=(w.1+1,w.2) := Prod.ext hx.symm hy
    exact he ▸ (ray_east_same C P hseam w (he ▸ hs.symm)).symm

theorem ray_walk_same {a : Cell} (C : Chain a a) (P : Finset Cell)
    (hseam : SeamEdgeList P C.edges) (Q : Cell→Prop)
    (hQ : ∀ z w,Q z→Q w→Occupied P z=Occupied P w)
    {u v : Cell} (hwalk : Walk Q u v) : cellRay C u=cellRay C v := by
  induction hwalk with
  | refl => rfl
  | @tail z w _ e ih =>
    exact ih.trans (ray_adj_same C P hseam z w e.2.2 (hQ z w e.1 e.2.1))

theorem ray_diff_implies_crossE {a : Cell} (C : Chain a a) (z : Cell)
    (hd : cellRay C z≠cellRay C (z.1+1,z.2)) :
    ∃ e∈C.edges,CrossE z e=true := by
  by_contra! hn
  have h0 : prodRay (CrossE z) C.edges=1 := by
    apply prodRay_one
    intro e he
    cases h : CrossE z e
    · rfl
    · exact False.elim (hn e he h)
  exact hd (sign_eq_of_prod_one (cellRay_square C z) ((east_toggle C z).trans h0))

theorem ray_diff_implies_crossN {a : Cell} (C : Chain a a) (z : Cell)
    (hd : cellRay C z≠cellRay C (z.1,z.2+1)) :
    ∃ e∈C.edges,CrossN z e=true := by
  by_contra! hn
  have h0 : prodRay (CrossN z) C.edges=1 := by
    apply prodRay_one
    intro e he
    cases h : CrossN z e
    · rfl
    · exact False.elim (hn e he h)
  exact hd (sign_eq_of_prod_one (cellRay_square C z) ((north_toggle C z).trans h0))

end GridCut

#print axioms GridCut.edge_east_toggle
#print axioms GridCut.edge_north_toggle
#print axioms GridCut.ray_walk_same
#print axioms GridCut.ray_diff_implies_crossE
#print axioms GridCut.ray_diff_implies_crossN

-- Strict pinned Lean4.33.1 direct stdin exit0 standard axioms only.

-- Append after all-wall, complement, no-pinch, seam-degree, ray-toggle sources.

namespace GridCut

def IsBoundaryEdge (P : Finset Cell) (e : Edge) : Prop :=
  (∃ z,CrossE z e=true ∧ Occupied P z≠Occupied P (z.1+1,z.2)) ∨
  (∃ z,CrossN z e=true ∧ Occupied P z≠Occupied P (z.1,z.2+1))

theorem boundary_edge_iff_neighbor (P : Finset Cell) (u v : Cell) :
    v∈SeamNeighbors P u ↔ IsBoundaryEdge P (u,v) := by
  constructor
  · intro hv
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
    have ha := (Finset.mem_filter.mp hd).2
    have hdlt := d.isLt
    by_cases h0 : d.val=0
    · right
      refine ⟨(u.1,u.2-1),?_,?_⟩
      · unfold CrossN DirPoint
        simp [h0]
      · simpa [Active,RingActive,h0] using ha
    · by_cases h1 : d.val=1
      · left
        refine ⟨(u.1-1,u.2),?_,?_⟩
        · unfold CrossE DirPoint
          simp [h1]
        · have h : Occupied P u≠Occupied P (u.1-1,u.2) := by
            simpa [Active,RingActive,h0,h1] using ha
          simpa using Ne.symm h
      · by_cases h2 : d.val=2
        · right
          refine ⟨(u.1-1,u.2-1),?_,?_⟩
          · unfold CrossN DirPoint
            simp [h2]
          · have h : Occupied P (u.1-1,u.2)≠Occupied P (u.1-1,u.2-1) := by
              simpa [Active,RingActive,h0,h1,h2] using ha
            simpa using Ne.symm h
        · left
          refine ⟨(u.1-1,u.2-1),?_,?_⟩
          · unfold CrossE DirPoint
            simp [h0,h1,h2]
          · simpa [Active,RingActive,h0,h1,h2] using ha
  · intro h
    rcases h with ⟨z,he,ho⟩|⟨z,he,ho⟩
    · unfold CrossE at he
      simp only [decide_eq_true_eq] at he
      rcases he with ⟨hx1,hx2,hy|hy⟩
      · have hz : z=(u.1-1,u.2) := by apply Prod.ext <;> omega
        have hv : v=DirPoint u 1 := by
          apply Prod.ext <;> simp [DirPoint] <;> omega
        subst z
        have hA : Active P u 1=true := by
          change (Occupied P u != Occupied P (u.1-1,u.2))=true
          simpa using Ne.symm (show Occupied P (u.1-1,u.2)≠Occupied P u from by
            simpa using ho)
        exact Finset.mem_image.mpr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩,hv.symm⟩
      · have hz : z=(u.1-1,u.2-1) := by apply Prod.ext <;> omega
        have hv : v=DirPoint u 3 := by
          apply Prod.ext <;> simp [DirPoint] <;> omega
        subst z
        have hA : Active P u 3=true := by
          simpa [Active,RingActive] using ho
        exact Finset.mem_image.mpr ⟨3,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩,hv.symm⟩
    · unfold CrossN at he
      simp only [decide_eq_true_eq] at he
      rcases he with ⟨hy1,hy2,hx|hx⟩
      · have hz : z=(u.1,u.2-1) := by apply Prod.ext <;> omega
        have hv : v=DirPoint u 0 := by
          apply Prod.ext <;> simp [DirPoint] <;> omega
        subst z
        have hA : Active P u 0=true := by
          simpa [Active,RingActive] using ho
        exact Finset.mem_image.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩,hv.symm⟩
      · have hz : z=(u.1-1,u.2-1) := by apply Prod.ext <;> omega
        have hv : v=DirPoint u 2 := by
          apply Prod.ext <;> simp [DirPoint] <;> omega
        subst z
        have hA : Active P u 2=true := by
          change (Occupied P (u.1-1,u.2) != Occupied P (u.1-1,u.2-1))=true
          simpa using Ne.symm (show Occupied P (u.1-1,u.2-1)≠Occupied P (u.1-1,u.2) from by
            simpa using ho)
        exact Finset.mem_image.mpr ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩,hv.symm⟩

theorem crossE_reverse (z : Cell) (e : Edge) :
    CrossE z (e.2,e.1)=CrossE z e := by
  unfold CrossE
  apply bool_eq_of_true_iff
  simp only [decide_eq_true_eq]
  tauto

theorem crossN_reverse (z : Cell) (e : Edge) :
    CrossN z (e.2,e.1)=CrossN z e := by
  unfold CrossN
  apply bool_eq_of_true_iff
  simp only [decide_eq_true_eq]
  tauto

theorem boundary_edge_symm (P : Finset Cell) (u v : Cell) :
    IsBoundaryEdge P (u,v) ↔ IsBoundaryEdge P (v,u) := by
  unfold IsBoundaryEdge
  simp_rw [crossE_reverse (e:=(u,v)),crossN_reverse (e:=(u,v))]

end GridCut

#print axioms GridCut.boundary_edge_iff_neighbor
#print axioms GridCut.boundary_edge_symm

-- Strict pinned Lean4.33.1 direct stdin exit0 standard axioms only.

-- Append after all-wall, complement, no-pinch, seam-degree, cell-ray-toggle sources.

namespace GridCut

theorem crossE_unique {z : Cell} {e f : Edge} (he : CrossE z e=true)
    (hf : CrossE z f=true) : f=e ∨ f=(e.2,e.1) := by
  unfold CrossE at he hf
  simp only [decide_eq_true_eq] at he hf
  rcases he with ⟨ex1,ex2,ey|ey⟩ <;> rcases hf with ⟨fx1,fx2,fy|fy⟩
  · left; apply Prod.ext <;> apply Prod.ext <;> omega
  · right; apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega
  · right; apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega
  · left; apply Prod.ext <;> apply Prod.ext <;> omega

theorem crossN_unique {z : Cell} {e f : Edge} (he : CrossN z e=true)
    (hf : CrossN z f=true) : f=e ∨ f=(e.2,e.1) := by
  unfold CrossN at he hf
  simp only [decide_eq_true_eq] at he hf
  rcases he with ⟨ey1,ey2,ex|ex⟩ <;> rcases hf with ⟨fy1,fy2,fx|fx⟩
  · left; apply Prod.ext <;> apply Prod.ext <;> omega
  · right; apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega
  · right; apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega
  · left; apply Prod.ext <;> apply Prod.ext <;> omega

theorem seed_east {a : Cell} (C : Chain a a) (P : Finset Cell)
    (hseam : SeamEdgeList P C.edges) (e : Edge) (l : List Edge)
    (hEq : C.edges=e::l) (hunique : ∀ f∈l,f≠e ∧ f≠(e.2,e.1))
    (z : Cell) (hc : CrossE z e=true) :
    ∃ u∈P,∃ v∉P,cellRay C u≠cellRay C v := by
  have ht : prodRay (CrossE z) l=1 := by
    apply prodRay_one
    intro f hf
    cases h : CrossE z f
    · rfl
    · rcases crossE_unique hc h with h|h
      · exact False.elim ((hunique f hf).1 h)
      · exact False.elim ((hunique f hf).2 h)
  have hprod : prodRay (CrossE z) C.edges= -1 := by
    rw [hEq]
    simp only [prodRay,List.map_cons,List.prod_cons] at *
    rw [hc,ht]
    rfl
  have hdiff : cellRay C z≠cellRay C (z.1+1,z.2) := by
    intro h
    have he := east_toggle C z
    rw [h,cellRay_square,hprod] at he
    omega
  have hmem : e∈C.edges := by rw [hEq]; simp
  have hse := (hseam e hmem).1 z hc
  by_cases hz : z∈P
  · have hw : (z.1+1,z.2)∉P := by
      intro hw
      exact hse (by simp [Occupied,hz,hw])
    exact ⟨z,hz,(z.1+1,z.2),hw,hdiff⟩
  · have hw : (z.1+1,z.2)∈P := by
      by_contra hn
      exact hse (by simp [Occupied,hz,hn])
    exact ⟨(z.1+1,z.2),hw,z,hz,Ne.symm hdiff⟩

theorem seed_north {a : Cell} (C : Chain a a) (P : Finset Cell)
    (hseam : SeamEdgeList P C.edges) (e : Edge) (l : List Edge)
    (hEq : C.edges=e::l) (hunique : ∀ f∈l,f≠e ∧ f≠(e.2,e.1))
    (z : Cell) (hc : CrossN z e=true) :
    ∃ u∈P,∃ v∉P,cellRay C u≠cellRay C v := by
  have ht : prodRay (CrossN z) l=1 := by
    apply prodRay_one
    intro f hf
    cases h : CrossN z f
    · rfl
    · rcases crossN_unique hc h with h|h
      · exact False.elim ((hunique f hf).1 h)
      · exact False.elim ((hunique f hf).2 h)
  have hprod : prodRay (CrossN z) C.edges= -1 := by
    rw [hEq]
    simp only [prodRay,List.map_cons,List.prod_cons] at *
    rw [hc,ht]
    rfl
  have hdiff : cellRay C z≠cellRay C (z.1,z.2+1) := by
    intro h
    have he := north_toggle C z
    rw [h,cellRay_square,hprod] at he
    omega
  have hmem : e∈C.edges := by rw [hEq]; simp
  have hse := (hseam e hmem).2 z hc
  by_cases hz : z∈P
  · have hw : (z.1,z.2+1)∉P := by
      intro hw
      exact hse (by simp [Occupied,hz,hw])
    exact ⟨z,hz,(z.1,z.2+1),hw,hdiff⟩
  · have hw : (z.1,z.2+1)∈P := by
      by_contra hn
      exact hse (by simp [Occupied,hz,hn])
    exact ⟨(z.1,z.2+1),hw,z,hz,Ne.symm hdiff⟩

/-- Any nonempty simple seam cycle has opposite ray signs on the two
occupancy classes, starting from its first edge. -/
theorem seed_from_cycle {a : Cell} (C : Chain a a) (P : Finset Cell)
    (hseam : SeamEdgeList P C.edges) (hne : C.edges≠[])
    (hfirst : ∀ e l, C.edges=e::l→∀ f∈l,f≠e ∧ f≠(e.2,e.1)) :
    ∃ u∈P,∃ v∉P,cellRay C u≠cellRay C v := by
  cases he : C.edges with
  | nil => exact False.elim (hne he)
  | cons e l =>
    have h := C.valid e (by rw [he]; simp)
    rcases adj_cases e.1 e.2 h with ⟨hx,hy|hy⟩|⟨hy,hx|hx⟩
    · apply seed_east C P hseam e l he (hfirst e l he) (e.1.1-1,e.1.2)
      unfold CrossE
      simp only [decide_eq_true_eq]
      exact ⟨by ring,by rw [← hx]; ring,Or.inl ⟨trivial,hy.symm⟩⟩
    · apply seed_east C P hseam e l he (hfirst e l he) (e.2.1-1,e.2.2)
      unfold CrossE
      simp only [decide_eq_true_eq]
      exact ⟨by rw [hx]; ring,by ring,Or.inr ⟨trivial,hy.symm⟩⟩
    · apply seed_north C P hseam e l he (hfirst e l he) (e.1.1,e.1.2-1)
      unfold CrossN
      simp only [decide_eq_true_eq]
      exact ⟨by ring,by rw [← hy]; ring,Or.inl ⟨trivial,hx.symm⟩⟩
    · apply seed_north C P hseam e l he (hfirst e l he) (e.2.1,e.2.2-1)
      unfold CrossN
      simp only [decide_eq_true_eq]
      exact ⟨by rw [hy]; ring,by ring,Or.inr ⟨trivial,hx.symm⟩⟩

/-- The whole-boundary uniqueness theorem: any seam-only nonempty closed
chain with nonrepeated first unoriented edge must contain every seam,
if both occupancy classes are connected. -/
theorem simple_cycle_contains_all_seams {a : Cell} (C : Chain a a)
    (P : Finset Cell) (hseam : SeamEdgeList P C.edges)
    (hne : C.edges≠[])
    (hfirst : ∀ e l,C.edges=e::l→∀ f∈l,f≠e ∧ f≠(e.2,e.1))
    (hconn : Connected P)
    (hcomp : ∀ u v,u∉P→v∉P→Walk (fun z=>z∉P) u v) :
    (∀ z,Occupied P z≠Occupied P (z.1+1,z.2)→∃ e∈C.edges,CrossE z e=true) ∧
    (∀ z,Occupied P z≠Occupied P (z.1,z.2+1)→∃ e∈C.edges,CrossN z e=true) := by
  obtain ⟨u,hu,v,hv,hdiff⟩ := seed_from_cycle C P hseam hne hfirst
  have hpos : ∀ z∈P,cellRay C z=cellRay C u := by
    intro z hz
    exact ray_walk_same C P hseam (fun w=>w∈P)
      (fun x y hx hy=>by simp [Occupied,hx,hy]) (hconn z hz u hu)
  have hneg : ∀ z∉P,cellRay C z=cellRay C v := by
    intro z hz
    exact ray_walk_same C P hseam (fun w=>w∉P)
      (fun x y hx hy=>by simp [Occupied,hx,hy]) (hcomp z v hz hv)
  have hop : ∀ z w,Occupied P z≠Occupied P w→cellRay C z≠cellRay C w := by
    intro z w h
    by_cases hz : z∈P <;> by_cases hw : w∈P
    · exact False.elim (h (by simp [Occupied,hz,hw]))
    · rw [hpos z hz,hneg w hw]
      exact hdiff
    · rw [hneg z hz,hpos w hw]
      exact Ne.symm hdiff
    · exact False.elim (h (by simp [Occupied,hz,hw]))
  exact ⟨fun z h=>ray_diff_implies_crossE C z (hop _ _ h),
    fun z h=>ray_diff_implies_crossN C z (hop _ _ h)⟩

end GridCut

#print axioms GridCut.seed_from_cycle
#print axioms GridCut.simple_cycle_contains_all_seams

-- Strict pinned Lean4.33.1 direct stdin exit0 standard axioms only.

-- Append after all-wall GridCut, complement and no-diagonal-pinch sources.

namespace GridCut

theorem outside_board_full_walk {p : ℕ} (P : Finset Cell)
    (hboard : ∀ z∈P,Board p z) (z : Cell) (hz : ¬Board p z) :
    Walk (fun z=>z∉P) z (-1,-1) := by
  have hG : ∀ z,¬Board p z→z∉P := fun z h hz => h (hboard z hz)
  unfold Board at hz
  have h : z.1<0∨(p:ℤ)≤z.1∨z.2<0∨(p:ℤ)≤z.2 := by omega
  rcases h with h|h|h|h
  · have h1 := walk_vertical (fun z=>z∉P) z.1 z.2 (-1) (by
        intro y _ _
        apply hG
        unfold Board
        dsimp
        omega)
    have h2 := walk_horizontal (fun z=>z∉P) z.1 (-1) (-1) (by
        intro x _ _
        apply hG
        unfold Board
        dsimp
        omega)
    exact h1.trans h2
  · have h1 := walk_vertical (fun z=>z∉P) z.1 z.2 (-1) (by
        intro y _ _
        apply hG
        unfold Board
        dsimp
        omega)
    have h2 := walk_horizontal (fun z=>z∉P) z.1 (-1) (-1) (by
        intro x _ _
        apply hG
        unfold Board
        dsimp
        omega)
    exact h1.trans h2
  · have h1 := walk_horizontal (fun z=>z∉P) z.1 (-1) z.2 (by
        intro x _ _
        apply hG
        unfold Board
        dsimp
        omega)
    have h2 := walk_vertical (fun z=>z∉P) (-1) z.2 (-1) (by
        intro y _ _
        apply hG
        unfold Board
        dsimp
        omega)
    exact h1.trans h2
  · have h1 := walk_horizontal (fun z=>z∉P) z.1 (-1) z.2 (by
        intro x _ _
        apply hG
        unfold Board
        dsimp
        omega)
    have h2 := walk_vertical (fun z=>z∉P) (-1) z.2 (-1) (by
        intro y _ _
        apply hG
        unfold Board
        dsimp
        omega)
    exact h1.trans h2

/-- Board complement connectivity extends to the entire lattice:
outside-board cells reach (-1,-1); one bottom corner must be absent from
a nonbar tile, giving a path from the board complement to the exterior. -/
theorem full_complement_connected_congruent {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ j,(tiles j).card=p) (ht : ∀ j,Connected (tiles j))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i : Fin p) :
    ∀ a b,a∉tiles i→b∉tiles i→Walk (fun z=>z∉tiles i) a b := by
  have hboard : ∀ z∈tiles i,Board p z := fun z hz => (hb z).mp ⟨i,hz⟩
  have hcomp := (complement_connected_congruent hp tiles hcard ht hcong hd hb hns i).2
  have hN := narrow_of_nonstraight tiles hcard ht hb (nonstraight_all tiles hcong hns) i
  have hex : ∃ x : ℤ,0≤x ∧ x<(p:ℤ) ∧ (x,0)∉tiles i := by
    by_cases h : ((0,0):Cell)∈tiles i
    · refine ⟨(p:ℤ)-1,by omega,by omega,?_⟩
      intro he
      have hn := (hN ((p:ℤ)-1,0) he (0,0) h).1
      dsimp at hn
      rw [sub_zero,abs_of_nonneg (by omega)] at hn
      omega
    · exact ⟨0,by omega,by omega,h⟩
  obtain ⟨x,hx0,hxp,hxn⟩ := hex
  have hqB : Board p (x,0) := by unfold Board; dsimp; omega
  have ho : ¬Board p (x,-1) := by unfold Board; dsimp; omega
  have hqn : (x,-1)∉tiles i := fun h => ho (hboard _ h)
  have hstep : Walk (fun z=>z∉tiles i) (x,0) (x,-1) :=
    Relation.ReflTransGen.single ⟨hxn,hqn,by norm_num [Adj]⟩
  have hqext := hstep.trans (outside_board_full_walk (tiles i) hboard (x,-1) ho)
  have hpath : ∀ z,z∉tiles i→Walk (fun z=>z∉tiles i) z (-1,-1) := by
    intro z hz
    by_cases hB : Board p z
    · have h := hcomp z (x,0) ⟨hB,hz⟩ ⟨hqB,hxn⟩
      exact (walk_mono (fun _ h=>h.2) h).trans hqext
    · exact outside_board_full_walk (tiles i) hboard z hB
  exact fun a b ha hb' => (hpath a ha).trans (walk_symm (hpath b hb'))

end GridCut

#print axioms GridCut.full_complement_connected_congruent

-- Strict pinned Lean4.33.1/Mathlib direct stdin exit0 standard axioms.

-- Append after all-wall, complement, no-pinch, seam-degree, ray-toggle and boundary-edge-equivalence sources.
-- Add imports Mathlib.Combinatorics.SimpleGraph.Matching and Mathlib.Data.Finset.Union at top.

namespace GridCut

def Corners (P : Finset Cell) : Finset Cell :=
  P.biUnion (fun z => {z,(z.1+1,z.2),(z.1,z.2+1),(z.1+1,z.2+1)})

theorem boundary_adj {P : Finset Cell} {e : Edge} (h : IsBoundaryEdge P e) :
    Adj e.1 e.2 := by
  rcases h with ⟨z,h,_⟩|⟨z,h,_⟩
  · unfold CrossE at h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨hx1,hx2,hy|hy⟩
    · rcases hy with ⟨hy1,hy2⟩
      simp [Adj,hx1,hx2,hy1,hy2]
    · rcases hy with ⟨hy1,hy2⟩
      simp [Adj,hx1,hx2,hy1,hy2]
  · unfold CrossN at h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨hy1,hy2,hx|hx⟩
    · rcases hx with ⟨hx1,hx2⟩
      simp [Adj,hx1,hx2,hy1,hy2]
    · rcases hx with ⟨hx1,hx2⟩
      simp [Adj,hx1,hx2,hy1,hy2]

theorem boundary_endpoints {P : Finset Cell} {e : Edge} (h : IsBoundaryEdge P e) :
    e.1∈Corners P ∧ e.2∈Corners P := by
  rcases h with ⟨z,he,ho⟩|⟨z,he,ho⟩
  · unfold CrossE at he
    simp only [decide_eq_true_eq] at he
    by_cases hz : z∈P
    · constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨z,hz,?_⟩ <;>
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff] <;> omega
    · have hz' : (z.1+1,z.2)∈P := by
        by_contra hn
        exact ho (by simp [Occupied,hz,hn])
      constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨(z.1+1,z.2),hz',?_⟩ <;>
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff] <;> omega
  · unfold CrossN at he
    simp only [decide_eq_true_eq] at he
    by_cases hz : z∈P
    · constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨z,hz,?_⟩ <;>
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff] <;> omega
    · have hz' : (z.1,z.2+1)∈P := by
        by_contra hn
        exact ho (by simp [Occupied,hz,hn])
      constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨(z.1,z.2+1),hz',?_⟩ <;>
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff] <;> omega

theorem boundary_nonempty {P : Finset Cell} (hP : P.Nonempty) :
    ∃ e : Edge,IsBoundaryEdge P e := by
  obtain ⟨a,ha⟩ := hP
  let X := P.image Prod.fst
  have hX : X.Nonempty := ⟨a.1,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp (Finset.max'_mem X hX)
  have hn : (z.1+1,z.2)∉P := by
    intro h
    have hh : z.1+1∈X := Finset.mem_image.mpr ⟨(z.1+1,z.2),h,rfl⟩
    have he := Finset.le_max' X _ hh
    omega
  refine ⟨((z.1+1,z.2),(z.1+1,z.2+1)),Or.inl ⟨z,?_,?_⟩⟩
  · simp [CrossE]
  · simp [Occupied,hz,hn]

theorem crossE_query_unique {z w : Cell} {e : Edge}
    (hz : CrossE z e=true) (hw : CrossE w e=true) : z=w := by
  unfold CrossE at *
  simp only [decide_eq_true_eq] at hz hw
  apply Prod.ext <;> omega

theorem crossN_query_unique {z w : Cell} {e : Edge}
    (hz : CrossN z e=true) (hw : CrossN w e=true) : z=w := by
  unfold CrossN at *
  simp only [decide_eq_true_eq] at hz hw
  apply Prod.ext <;> omega

theorem crossE_not_crossN {z w : Cell} {e : Edge}
    (hz : CrossE z e=true) (hw : CrossN w e=true) : False := by
  unfold CrossE at hz
  unfold CrossN at hw
  simp only [decide_eq_true_eq] at hz hw
  omega

theorem seam_edge_all_queries {P : Finset Cell} {e : Edge} (h : IsBoundaryEdge P e) :
    (∀ z,CrossE z e=true→Occupied P z≠Occupied P (z.1+1,z.2)) ∧
    (∀ z,CrossN z e=true→Occupied P z≠Occupied P (z.1,z.2+1)) := by
  rcases h with ⟨z,hz,ho⟩|⟨z,hz,ho⟩
  · exact ⟨fun w hw => (crossE_query_unique hz hw) ▸ ho,
      fun w hw => False.elim (crossE_not_crossN hz hw)⟩
  · exact ⟨fun w hw=>False.elim (crossE_not_crossN hw hz),
      fun w hw=>(crossN_query_unique hz hw) ▸ ho⟩

def SeamGraph (P : Finset Cell) : SimpleGraph ↥(Corners P) where
  Adj a b := IsBoundaryEdge P (a.val,b.val)
  symm := ⟨by intro a b h; exact (boundary_edge_symm P a.val b.val).mp h⟩
  loopless := ⟨by
    intro a h
    have he := boundary_adj h
    unfold Adj at he
    simp at he⟩

theorem seamGraph_degree (P : Finset Cell) (v : ↥(Corners P)) :
    ((SeamGraph P).neighborSet v).ncard=(SeamNeighbors P v.val).card := by
  let G := SeamGraph P
  have he : Subtype.val '' (G.neighborSet v) = ↑(SeamNeighbors P v.val) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := hz
      exact (boundary_edge_iff_neighbor P v.val a.val).mpr ha
    · intro hz
      have h := (boundary_edge_iff_neighbor P v.val z).mp hz
      exact ⟨⟨z,(boundary_endpoints h).2⟩,h,rfl⟩
  change (G.neighborSet v).ncard=_
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,he,Set.ncard_coe_finset]

theorem seamGraph_isCycles (P : Finset Cell)
    (hdeg : ∀ z,(SeamNeighbors P z).card=0∨(SeamNeighbors P z).card=2) :
    (SeamGraph P).IsCycles := by
  intro v hv
  rw [seamGraph_degree]
  rcases hdeg v.val with h|h
  · obtain ⟨a,ha⟩ := hv
    have hm := (boundary_edge_iff_neighbor P v.val a.val).mpr ha
    have hpos := Finset.card_pos.mpr ⟨a.val,hm⟩
    omega
  · exact h

theorem seamGraph_has_cycle (P : Finset Cell) (hP : P.Nonempty)
    (hdeg : ∀ z,(SeamNeighbors P z).card=0∨(SeamNeighbors P z).card=2) :
    ∃ a : ↥(Corners P),∃ w : (SeamGraph P).Walk a a,w.IsCycle := by
  classical
  obtain ⟨e,he⟩ := boundary_nonempty hP
  let a : ↥(Corners P) := ⟨e.1,(boundary_endpoints he).1⟩
  let b : ↥(Corners P) := ⟨e.2,(boundary_endpoints he).2⟩
  have hadj : (SeamGraph P).Adj a b := he
  have hcyc := seamGraph_isCycles P hdeg
  obtain ⟨u,w,hw,_⟩ := SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp
    ⟨hadj,hcyc.reachable_deleteEdges hadj⟩
  exact ⟨u,w,hw⟩

end GridCut

#print axioms GridCut.seamGraph_has_cycle

-- Strict pinned Lean4.33.1 direct stdin exit0; standard axioms only.

-- Append after all-wall, complement, no-pinch, seam-degree, ray-toggle,
-- boundary-edge-equivalence, simple-cycle-all-seams, full-lattice-complement,
-- and finite-seam-cycle sources. Imports: Mathlib.Combinatorics.SimpleGraph.Matching,
-- Mathlib.Data.Finset.Union at file top.

namespace GridCut
open SimpleGraph

noncomputable def graphWalkChain (P : Finset Cell) {u v : ↥(Corners P)}
    (w : (SeamGraph P).Walk u v) : Chain u.val v.val := by
  induction w with
  | nil => exact Chain.nil _
  | @cons u v w h p ih =>
    exact (Chain.single u.val v.val (boundary_adj h)).append ih

theorem graphWalkChain_seams (P : Finset Cell) {u v : ↥(Corners P)}
    (w : (SeamGraph P).Walk u v) :
    SeamEdgeList P (graphWalkChain P w).edges := by
  induction w with
  | nil =>
    intro e he
    simp [graphWalkChain,Chain.nil] at he
  | @cons u v w h p ih =>
    intro e he
    change e∈(u.val,v.val)::(graphWalkChain P p).edges at he
    rcases List.mem_cons.mp he with rfl|he
    · exact seam_edge_all_queries h
    · exact ih e he

theorem graphWalkChain_edge_witness (P : Finset Cell) {u v : ↥(Corners P)}
    (w : (SeamGraph P).Walk u v) (e : Edge) (he : e∈(graphWalkChain P w).edges) :
    ∃ x y : ↥(Corners P), e=(x.val,y.val) ∧ s(x,y)∈w.edges := by
  induction w with
  | nil => simp [graphWalkChain,Chain.nil] at he
  | @cons u v w h p ih =>
    change e∈(u.val,v.val)::(graphWalkChain P p).edges at he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨u,v,rfl,by simp⟩
    · obtain ⟨x,y,hxy,hm⟩ := ih he
      exact ⟨x,y,hxy,by simp [hm]⟩

theorem graphWalkChain_first_unique (P : Finset Cell) {u v : ↥(Corners P)}
    (w : (SeamGraph P).Walk u v) (ht : w.IsTrail)
    (e : Edge) (l : List Edge) (he : (graphWalkChain P w).edges=e::l) :
    ∀ f∈l,f≠e ∧ f≠(e.2,e.1) := by
  cases w with
  | nil => simp [graphWalkChain,Chain.nil] at he
  | @cons u v w h p =>
    change (u.val,v.val)::(graphWalkChain P p).edges=e::l at he
    injection he with he1 he2
    subst e
    subst l
    have hn := (SimpleGraph.Walk.isTrail_cons h p).mp ht |>.2
    intro f hf
    obtain ⟨x,y,hxy,hm⟩ := graphWalkChain_edge_witness P p f hf
    constructor
    · intro heq
      have hEq : (x.val,y.val)=(u.val,v.val) := hxy.symm.trans heq
      have hx : x=u := Subtype.ext (congrArg Prod.fst hEq)
      have hy : y=v := Subtype.ext (congrArg Prod.snd hEq)
      exact hn (by simpa [hx,hy] using hm)
    · intro heq
      have hEq : (x.val,y.val)=(v.val,u.val) := hxy.symm.trans heq
      have hx : x=v := Subtype.ext (congrArg Prod.fst hEq)
      have hy : y=u := Subtype.ext (congrArg Prod.snd hEq)
      exact hn (by simpa [hx,hy,Sym2.eq_swap] using hm)

theorem graphWalkChain_nonempty (P : Finset Cell) {u : ↥(Corners P)}
    (w : (SeamGraph P).Walk u u) (hc : w.IsCycle) :
    (graphWalkChain P w).edges≠[] := by
  intro h
  cases w with
  | nil => exact hc.ne_nil rfl
  | cons => simp [graphWalkChain,Chain.append,Chain.single] at h

/-- A finite degree-2 seam graph of a connected set with connected full
complement has one actual simple graph cycle containing ALL its seams. -/
theorem actual_single_boundary_cycle (P : Finset Cell) (hP : P.Nonempty)
    (hdeg : ∀ z,(SeamNeighbors P z).card=0∨(SeamNeighbors P z).card=2)
    (hconn : Connected P)
    (hcomp : ∀ u v,u∉P→v∉P→Walk (fun z=>z∉P) u v) :
    ∃ u : ↥(Corners P),∃ w : (SeamGraph P).Walk u u,w.IsCycle ∧
      (∀ z,Occupied P z≠Occupied P (z.1+1,z.2)→
        ∃ e∈(graphWalkChain P w).edges,CrossE z e=true) ∧
      (∀ z,Occupied P z≠Occupied P (z.1,z.2+1)→
        ∃ e∈(graphWalkChain P w).edges,CrossN z e=true) := by
  obtain ⟨u,w,hw⟩ := seamGraph_has_cycle P hP hdeg
  exact ⟨u,w,hw,simple_cycle_contains_all_seams (graphWalkChain P w) P
    (graphWalkChain_seams P w) (graphWalkChain_nonempty P w hw)
    (graphWalkChain_first_unique P w hw.isTrail) hconn hcomp⟩

theorem tiling_single_boundary_cycle {p : ℕ} (hp : 0<p)
    (tiles : Fin p→Finset Cell)
    (hcard : ∀ j,(tiles j).card=p) (ht : ∀ j,Connected (tiles j))
    (hcong : ∀ i j,Congruent (tiles i) (tiles j))
    (hdisj : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hcover : ∀ z,(∃ j,z∈tiles j)↔Board p z)
    (hns : ∃ i,¬Straight (tiles i)) (i : Fin p) :
    ∃ u : ↥(Corners (tiles i)),∃ w : (SeamGraph (tiles i)).Walk u u,w.IsCycle ∧
      (∀ z,Occupied (tiles i) z≠Occupied (tiles i) (z.1+1,z.2)→
        ∃ e∈(graphWalkChain (tiles i) w).edges,CrossE z e=true) ∧
      (∀ z,Occupied (tiles i) z≠Occupied (tiles i) (z.1,z.2+1)→
        ∃ e∈(graphWalkChain (tiles i) w).edges,CrossN z e=true) :=
  actual_single_boundary_cycle (tiles i) (Finset.card_pos.mp (by rw [hcard]; exact hp))
    (tiling_seam_degree hp tiles hcard ht hcong hdisj hcover hns i)
    (ht i) (full_complement_connected_congruent hp tiles hcard ht hcong hdisj hcover hns i)

end GridCut

#print axioms GridCut.actual_single_boundary_cycle
#print axioms GridCut.tiling_single_boundary_cycle

-- Complete actual tiling single simple perimeter cycle, strict pinned
-- Lean4.33.1/Mathlib direct stdin exit0, standard axioms only.

namespace PrimeVertexCurvature
open scoped BigOperators
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard

def curvature (n : ℕ) : ℤ := (if n=1 then 1 else 0)-(if n=3 then 1 else 0)

theorem curvature_arith (n1 n3 k t : ℕ)
    (hs : t=2*k+n1+n3) (h3 : 3*n3≤t)
    (ht : t=0∨t=1∨t=2∨t=4) :
    (if t=1 then (1:ℤ) else 0)≤(n1:ℤ)-(n3:ℤ) := by
  rcases ht with h|h|h|h <;> split_ifs <;> omega

theorem pointwise_curvature {ι : Type*} [Fintype ι]
    (q : ι→ℕ) (hlocal : ∀ i,q i≤4)
    (htotal : (∑i,q i)=0∨(∑i,q i)=1∨(∑i,q i)=2∨(∑i,q i)=4) :
    (if (∑i,q i)=1 then (1:ℤ) else 0) ≤ ∑i,curvature (q i) := by
  classical
  let N1 : ℕ := ∑ i,if q i=1 then 1 else 0
  let N3 : ℕ := ∑ i,if q i=3 then 1 else 0
  have hpoint (i:ι) : q i=2*(q i/2)+(if q i=1 then 1 else 0)+(if q i=3 then 1 else 0) := by
    have hi:=hlocal i
    split_ifs <;> omega
  have h3 (i:ι) : 3*(if q i=3 then 1 else 0)≤q i := by split_ifs <;> omega
  have h3sum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _=>h3 i)
  rw [←Finset.mul_sum] at h3sum
  change 3*N3≤∑i,q i at h3sum
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  change (∑i,q i)=2*(∑i,q i/2)+N1+N3 at hsum
  have hcurv : (∑i,curvature (q i))=(N1:ℤ)-(N3:ℤ) := by
    unfold curvature N1 N3
    rw [Finset.sum_sub_distrib]
    push_cast
    rfl
  rw [hcurv]
  exact curvature_arith N1 N3 (∑i,q i/2) (∑i,q i) hsum h3sum htotal
end PrimeVertexCurvature
#print axioms PrimeVertexCurvature.pointwise_curvature

namespace PrimeVertexCurvature
open scoped BigOperators
open GridCut PrimeCheckerboardMembership PrimeBoundaryCheckerboard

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

/-- An exact local curvature budget, before any planar graph argument.
The four occupied quadrants around every grid vertex are partitioned
by the actual tile copies. -/
theorem actual_vertex_curvature {p : ℕ}
    (tiles : Fin p→Finset Cell)
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃i,z∈tiles i)↔Board p z) (v : Cell) :
    (if (quad v∩board p).card=1 then (1:ℤ) else 0)≤
      ∑i:Fin p,curvature ((tiles i∩quad v).card) := by
  let R := quad v∩board p
  have hR (i:Fin p) : tiles i∩quad v=tiles i∩R := by
    ext z
    constructor
    · rintro h
      obtain ⟨ht,hq⟩:=Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨ht,Finset.mem_inter.mpr ⟨hq,(board_mem p z).mpr ((hb z).mp ⟨i,ht⟩)⟩⟩
    · intro h
      obtain ⟨ht,hr⟩:=Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨ht,(Finset.mem_inter.mp hr).1⟩
  let q := fun i:Fin p=>(tiles i∩quad v).card
  have hq (i:Fin p) : q i≤4 := by
    have h := Finset.card_le_card (Finset.inter_subset_right : tiles i∩quad v⊆quad v)
    rw [quad_card] at h
    exact h
  have hsum : (∑i:Fin p,q i)=R.card := by
    have h := wall_card_partition tiles R hd (fun z hz=>(hb z).mpr ((board_mem p z).mp (Finset.mem_inter.mp hz).2))
    simp only [q,hR]
    exact h
  have hcases : (∑i:Fin p,q i)=0∨(∑i:Fin p,q i)=1∨(∑i:Fin p,q i)=2∨(∑i:Fin p,q i)=4 := by
    rw [hsum]
    exact board_quad_card_cases p v
  have h := pointwise_curvature q hq hcases
  rw [hsum] at h
  exact h

/-- Sum the exact vertex inequality over any selected finite set of
vertices. In particular selecting one congruence class gives a
curvature constraint independent of cell and wall counts. -/
theorem vertex_curvature_set {p : ℕ}
    (tiles : Fin p→Finset Cell)
    (hd : ∀ i j,i≠j→Disjoint (tiles i) (tiles j))
    (hb : ∀ z,(∃i,z∈tiles i)↔Board p z) (V : Finset Cell) :
    (∑ v∈V,if (quad v∩board p).card=1 then (1:ℤ) else 0)≤
      ∑i:Fin p,∑ v∈V,curvature ((tiles i∩quad v).card) := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun v _=>actual_vertex_curvature tiles hd hb v)
end PrimeVertexCurvature
#print axioms PrimeVertexCurvature.actual_vertex_curvature
#print axioms PrimeVertexCurvature.vertex_curvature_set
