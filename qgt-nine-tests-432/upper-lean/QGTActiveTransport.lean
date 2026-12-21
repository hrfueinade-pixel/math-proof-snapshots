import QGTEdgeTransport

namespace QGTUpper

def RectL {I : Type} (h : I → Nat) := Sigma fun i => Fin (h i)
def RectE {I : Type} (h w : I → Nat) := Sigma fun i => Fin (h i) × Fin (w i)
def RectQ {I : Type} (h w : I → Nat) := (RectL h → Bool) × (RectL w → Bool)
def rectEL {I : Type} {h w : I → Nat} (e : RectE h w) : RectL h := ⟨e.1,e.2.1⟩
def rectER {I : Type} {h w : I → Nat} (e : RectE h w) : RectL w := ⟨e.1,e.2.2⟩
def rectAns {I : Type} {h w : I → Nat} (q : RectQ h w) (e : RectE h w) :=
  answer q.1 q.2 (rectEL e) (rectER e)
def rectStrategy {I : Type} (h w : I → Nat) (d : Nat) :=
  Wins (components (L := fun i => Fin (h i)) (R := fun i => Fin (w i))) d

theorem rectEdgeBridge {I : Type} (h w : I → Nat) (d : Nat) :
    EdgeWin (rectAns (h := h) (w := w)) (fun _ => True) d ↔ rectStrategy h w d := by
  have lift_eq : edgeLift (rectEL (h := h) (w := w)) rectER (fun _ => True) =
      components := by
    funext l r
    apply propext
    constructor
    · rintro ⟨e, hl, hr, -⟩
      exact (congrArg Sigma.fst hl).symm.trans (congrArg Sigma.fst hr)
    · rcases l with ⟨i,x⟩
      rcases r with ⟨j,y⟩
      intro hj
      change i = j at hj
      subst j
      exact ⟨⟨i,(x,y)⟩,rfl,rfl,True.intro⟩
  unfold rectStrategy
  rw [← lift_eq]
  apply edgeWin_iff_wins
  rintro ⟨i,x,y⟩ ⟨j,u,v⟩ hl hr
  have he : i = j := congrArg Sigma.fst hl
  subst j
  have hx := congrArg (fun z : RectL h => z.2.val) hl
  have hy := congrArg (fun z : RectL w => z.2.val) hr
  have ex : x = u := Fin.ext hx
  have ey : y = v := Fin.ext hy
  subst u
  subst v
  rfl

def Active {I : Type} (h w : I → Nat) := {i : I // 0 < h i ∧ 0 < w i}

/-- Injective map of occupied components, with a separate choice of transpose
for each source component. The target may contain extra components. -/
structure RectEmbedding {I J : Type} (h w : I → Nat) (H W : J → Nat) where
  site : Active h w → Active H W
  inject : ∀ {i j}, site i = site j → i = j
  flip : Active h w → Bool
  left_eq : ∀ i, H (site i).1 = if flip i then w i.1 else h i.1
  right_eq : ∀ i, W (site i).1 = if flip i then h i.1 else w i.1

namespace RectEmbedding

variable {I J : Type} {h w : I → Nat} {H W : J → Nat}

def activeOf (e : RectE h w) : Active h w :=
  ⟨e.1, Nat.zero_lt_of_lt e.2.1.isLt, Nat.zero_lt_of_lt e.2.2.isLt⟩

def coord (m : RectEmbedding h w H W) (i : Active h w)
    (xy : Fin (h i.1) × Fin (w i.1)) : Fin (H (m.site i).1) × Fin (W (m.site i).1) :=
    if b : m.flip i = true then
      (Fin.cast (by simpa [b] using (m.left_eq i).symm) xy.2,
        Fin.cast (by simpa [b] using (m.right_eq i).symm) xy.1)
    else
      (Fin.cast (by simpa [b] using (m.left_eq i).symm) xy.1,
        Fin.cast (by simpa [b] using (m.right_eq i).symm) xy.2)

def edge (m : RectEmbedding h w H W) (e : RectE h w) : RectE H W :=
  ⟨(m.site (activeOf e)).1, m.coord (activeOf e) e.2⟩

theorem edge_injective (m : RectEmbedding h w H W) {e f : RectE h w}
    (eq : m.edge e = m.edge f) : e = f := by
  have hs : m.site (activeOf e) = m.site (activeOf f) :=
    Subtype.ext (congrArg Sigma.fst eq)
  have hi := congrArg Subtype.val (m.inject hs)
  rcases e with ⟨i,x,y⟩
  rcases f with ⟨j,u,v⟩
  change i = j at hi
  subst j
  have el := congrArg (fun z : RectE H W => z.2.1.val) eq
  have er := congrArg (fun z : RectE H W => z.2.2.val) eq
  let s : Active h w := activeOf (⟨i,(x,y)⟩ : RectE h w)
  change (m.coord s (x,y)).1.val = (m.coord s (u,v)).1.val at el
  change (m.coord s (x,y)).2.val = (m.coord s (u,v)).2.val at er
  by_cases b : m.flip s = true
  · simp only [coord, dif_pos b] at el er
    have hx : x = u := Fin.ext er
    have hy : y = v := Fin.ext el
    subst u; subst v; rfl
  · simp only [coord, dif_neg b] at el er
    have hx : x = u := Fin.ext el
    have hy : y = v := Fin.ext er
    subst u; subst v; rfl

def query (m : RectEmbedding h w H W) (q : RectQ H W) : RectQ h w :=
  (fun l => if p : 0 < h l.1 ∧ 0 < w l.1 then
    let i : Active h w := ⟨l.1,p⟩
    if b : m.flip i = true then
      q.2 ⟨(m.site i).1, Fin.cast (by simpa [b] using (m.right_eq i).symm) l.2⟩
    else
      q.1 ⟨(m.site i).1, Fin.cast (by simpa [b] using (m.left_eq i).symm) l.2⟩
   else false,
   fun r => if p : 0 < h r.1 ∧ 0 < w r.1 then
    let i : Active h w := ⟨r.1,p⟩
    if b : m.flip i = true then
      q.1 ⟨(m.site i).1, Fin.cast (by simpa [b] using (m.left_eq i).symm) r.2⟩
    else
      q.2 ⟨(m.site i).1, Fin.cast (by simpa [b] using (m.right_eq i).symm) r.2⟩
   else false)

theorem answer_preserved (m : RectEmbedding h w H W) (q : RectQ H W) (e : RectE h w) :
    rectAns (m.query q) e = rectAns q (m.edge e) := by
  rcases e with ⟨i,x,y⟩
  have hp : 0 < h i ∧ 0 < w i :=
    ⟨Nat.zero_lt_of_lt x.isLt, Nat.zero_lt_of_lt y.isLt⟩
  by_cases b : m.flip ⟨i,hp⟩ = true
  · dsimp only [rectAns, query, rectEL, rectER, edge, coord, activeOf, answer]
    simp only [dif_pos hp, dif_pos b]
    exact Nat.add_comm _ _
  · dsimp only [rectAns, query, rectEL, rectER, edge, coord, activeOf, answer]
    simp only [dif_pos hp, dif_neg b]

theorem pull (m : RectEmbedding h w H W) (d : Nat)
    (hs : rectStrategy H W d) : rectStrategy h w d := by
  apply (rectEdgeBridge h w d).mp
  exact edgeWin_pull m.edge m.edge_injective rectAns rectAns m.query
    m.answer_preserved d _ _ (fun _ _ => True.intro) ((rectEdgeBridge H W d).mpr hs)

end RectEmbedding

theorem rectStrategy_congr_active {I J : Type} {h w : I → Nat} {H W : J → Nat}
    (forward : RectEmbedding h w H W) (backward : RectEmbedding H W h w) (d : Nat) :
    rectStrategy h w d ↔ rectStrategy H W d :=
  ⟨backward.pull d, forward.pull d⟩

#print axioms rectEdgeBridge
#print axioms RectEmbedding.answer_preserved
#print axioms rectStrategy_congr_active

theorem rectStrategy_drop_empty {I : Type} (h w : I → Nat) (d : Nat) :
    rectStrategy h w d ↔ rectStrategy (fun i : Active h w => h i.1) (fun i => w i.1) d := by
  apply rectStrategy_congr_active
  · refine ⟨fun i => ⟨i,i.2⟩, ?_, fun _ => false, fun _ => rfl, fun _ => rfl⟩
    intro i j eq
    exact congrArg Subtype.val eq
  · refine ⟨Subtype.val, ?_, fun _ => false, fun _ => rfl, fun _ => rfl⟩
    intro i j eq
    exact Subtype.ext eq

def orientedHeight {I : Type} (h w : I → Nat) (flip : I → Bool) :=
  fun i => if flip i then w i else h i

def orientedWidth {I : Type} (h w : I → Nat) (flip : I → Bool) :=
  fun i => if flip i then h i else w i

theorem rectStrategy_flip_some {I : Type} (h w : I → Nat) (flip : I → Bool) (d : Nat) :
    rectStrategy h w d ↔ rectStrategy (orientedHeight h w flip) (orientedWidth h w flip) d := by
  let site (i : Active h w) : Active (orientedHeight h w flip) (orientedWidth h w flip) :=
    ⟨i.1, by
      cases b : flip i.1
      · simpa only [orientedHeight, orientedWidth, b, Bool.false_eq_true, if_false] using i.2
      · simpa only [orientedHeight, orientedWidth, b, if_true, and_comm] using i.2⟩
  let back (i : Active (orientedHeight h w flip) (orientedWidth h w flip)) : Active h w :=
    ⟨i.1, by
      cases b : flip i.1
      · simpa only [orientedHeight, orientedWidth, b, Bool.false_eq_true, if_false] using i.2
      · simpa only [orientedHeight, orientedWidth, b, if_true, and_comm] using i.2⟩
  apply rectStrategy_congr_active
  · refine ⟨site, ?_, fun i => flip i.1, fun _ => rfl, fun _ => rfl⟩
    intro i j eq
    exact Subtype.ext (congrArg (fun z => z.1) (show site i = site j from eq))
  · refine ⟨back, ?_, fun i => flip i.1, ?_, ?_⟩
    · intro i j eq
      exact Subtype.ext (congrArg (fun z => z.1) (show back i = back j from eq))
    · intro i
      cases b : flip i.1 <;> simp [orientedHeight, orientedWidth, back, b]
    · intro i
      cases b : flip i.1 <;> simp [orientedHeight, orientedWidth, back, b]

theorem rectStrategy_reindex {I J : Type} (f : I → J) (g : J → I)
    (gf : ∀ i, g (f i) = i) (fg : ∀ j, f (g j) = j)
    (h w : J → Nat) (d : Nat) :
    rectStrategy (h ∘ f) (w ∘ f) d ↔ rectStrategy h w d := by
  let site (i : Active (h ∘ f) (w ∘ f)) : Active h w := ⟨f i.1, i.2⟩
  let back (j : Active h w) : Active (h ∘ f) (w ∘ f) :=
    ⟨g j.1, by simpa only [Function.comp_apply, fg] using j.2⟩
  apply rectStrategy_congr_active
  · refine ⟨site, ?_, fun _ => false, fun _ => rfl, fun _ => rfl⟩
    intro i j eq
    exact Subtype.ext (by simpa only [site, gf] using congrArg (fun s => g s.1) eq)
  · refine ⟨back, ?_, fun _ => false, ?_, ?_⟩
    · intro i j eq
      exact Subtype.ext (by simpa only [back, fg] using congrArg (fun s => f s.1) eq)
    · intro j
      simp [back, fg]
    · intro j
      simp [back, fg]

#print axioms rectStrategy_drop_empty
#print axioms rectStrategy_flip_some
#print axioms rectStrategy_reindex

end QGTUpper
