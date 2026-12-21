import QGTUpper

namespace QGTUpper

/-- Edge-domain strategy semantics, independent of the representation of queries. -/
def EdgeWin {E Q : Type} (ans : Q → E → Nat) (P : E → Prop) : Nat → Prop
  | 0 => ∀ x y, P x → P y → x = y
  | n+1 => ∃ q : Q, ∀ j, j < 3 →
      EdgeWin ans (fun x => P x ∧ ans q x = j) n

/-- Pull back a strategy along an injective map of candidate edges, assuming
every query can be transported. No requirement to map inactive vertices. -/
theorem edgeWin_pull {E E' Q Q' : Type} (f : E' → E)
    (hf : ∀ {x y}, f x = f y → x = y)
    (A : Q → E → Nat) (A' : Q' → E' → Nat)
    (F : Q → Q') (transport : ∀ q x, A' (F q) x = A q (f x))
    (n : Nat) (P : E → Prop) (P' : E' → Prop)
    (sub : ∀ x, P' x → P (f x)) (win : EdgeWin A P n) :
    EdgeWin A' P' n := by
  induction n generalizing P P' with
  | zero =>
    intro x y hx hy
    exact hf (win (f x) (f y) (sub x hx) (sub y hy))
  | succ n ih =>
    rcases win with ⟨q, h⟩
    refine ⟨F q, ?_⟩
    intro j hj
    apply ih (fun x => P x ∧ A q x = j) (fun x => P' x ∧ A' (F q) x = j) _ (h j hj)
    intro x hx
    exact ⟨sub x hx.1, (transport q x).symm.trans hx.2⟩

/-- Any relation supported on a joint injection of edge coordinates has exactly
the strategy semantics of its edge predicate. The existential avoids casts
between dependent fibers in the candidate relation. -/
def edgeLift {E L R : Type} (left : E → L) (right : E → R)
    (P : E → Prop) (l : L) (r : R) : Prop :=
  ∃ e : E, left e = l ∧ right e = r ∧ P e

theorem edgeWin_iff_wins {E L R : Type} (left : E → L) (right : E → R)
    (joint : ∀ {x y}, left x = left y → right x = right y → x = y)
    (n : Nat) (P : E → Prop) :
    EdgeWin (fun q : (L → Bool) × (R → Bool) => fun e =>
      answer q.1 q.2 (left e) (right e)) P n ↔ Wins (edgeLift left right P) n := by
  induction n generalizing P with
  | zero =>
    constructor
    · intro h l r l' r' h1 h2
      obtain ⟨x, rfl, rfl, hx⟩ := h1
      obtain ⟨y, rfl, rfl, hy⟩ := h2
      have e : x = y := h x y hx hy
      subst y
      exact ⟨rfl, rfl⟩
    · intro h x y hx hy
      have eqs := h (left x) (right x) (left y) (right y)
        ⟨x, rfl, rfl, hx⟩ ⟨y, rfl, rfl, hy⟩
      exact joint eqs.1 eqs.2
  | succ n ih =>
    have commute (A : L → Bool) (B : R → Bool) (j : Nat) :
        edgeLift left right (fun e => P e ∧ answer A B (left e) (right e) = j) =
          Split (edgeLift left right P) A B j := by
      funext l r
      apply propext
      constructor
      · rintro ⟨e, rfl, rfl, hp, ha⟩
        exact ⟨⟨e, rfl, rfl, hp⟩, ha⟩
      · rintro ⟨⟨e, rfl, rfl, hp⟩, ha⟩
        exact ⟨e, rfl, rfl, hp, ha⟩
    constructor
    · rintro ⟨⟨A,B⟩,h⟩
      refine ⟨A,B,?_⟩
      intro j hj
      rw [← commute A B j]
      exact (ih _).mp (h j hj)
    · rintro ⟨A,B,h⟩
      refine ⟨(A,B),?_⟩
      intro j hj
      apply (ih _).mpr
      rw [commute A B j]
      exact h j hj

#print axioms edgeWin_pull
#print axioms edgeWin_iff_wins

end QGTUpper
