import QGTActiveTransport
import QGTEdgeCapacity
namespace QGTUpper
theorem ofFn_inj_nodup {A : Type} {n : Nat} (f : Fin n → A)
    (inj : ∀ x y, f x = f y → x = y) : (List.ofFn f).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hh he
  rw [List.getElem_ofFn, List.getElem_ofFn] at he
  have eq := congrArg Fin.val (inj _ _ he)
  change i = j at eq
  exact (Nat.ne_of_lt hh) eq

theorem flatMap_nd {A B : Type} (xs : List A) (f : A → List B)
    (nd : xs.Nodup) (fib : ∀ x, (f x).Nodup)
    (dis : ∀ x y, x ≠ y → ∀ a, a ∈ f x → a ∉ f y) :
    (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => fib x, ?_⟩
  apply List.Pairwise.imp (R := fun a b : A => a ≠ b) _ nd
  intro x y h a ha b hb e
  apply dis x y h a ha
  rw [e]
  exact hb

def rowList {I : Type} (h w : I → Nat) (i : I) (x : Fin (h i)) : List (RectE h w) :=
  List.ofFn (fun y : Fin (w i) => ⟨i,(x,y)⟩)

def componentList {I : Type} (h w : I → Nat) (i : I) : List (RectE h w) :=
  (List.ofFn (fun x : Fin (h i) => x)).flatMap (rowList h w i)

theorem rowList_nodup {I : Type} (h w : I → Nat) (i : I) (x : Fin (h i)) :
    (rowList h w i x).Nodup := by
  apply ofFn_inj_nodup
  intro a b eq
  exact Fin.ext (congrArg (fun z : RectE h w => z.2.2.val) eq)

theorem componentList_nodup {I : Type} (h w : I → Nat) (i : I) :
    (componentList h w i).Nodup := by
  apply flatMap_nd
  · exact ofFn_inj_nodup _ (fun _ _ e => e)
  · exact rowList_nodup h w i
  · intro a b hab z ha hb
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨v, eq⟩ := List.mem_ofFn.mp hb
    exact hab (Fin.ext (congrArg (fun z : RectE h w => z.2.1.val) eq).symm)

theorem componentList_index {I : Type} (h w : I → Nat) (i : I)
    (z : RectE h w) (hz : z ∈ componentList h w i) : z.1 = i := by
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hz
  obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hx
  rfl

theorem flatMap_const_length {A B : Type} (xs : List A) (f : A → List B) (m : Nat)
    (hc : ∀ a, (f a).length = m) : (xs.flatMap f).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, hc, ih, Nat.add_mul, Nat.add_comm]

theorem componentList_length {I : Type} (h w : I → Nat) (i : I) :
    (componentList h w i).length = h i * w i := by
  unfold componentList
  rw [flatMap_const_length _ (rowList h w i) (w i) (fun _ => List.length_ofFn), List.length_ofFn]

def rectList {I : Type} (h w : I → Nat) (is : List I) : List (RectE h w) :=
  is.flatMap (componentList h w)

theorem rectList_nodup {I : Type} (h w : I → Nat) (is : List I) (nd : is.Nodup) :
    (rectList h w is).Nodup := by
  apply flatMap_nd _ _ nd (componentList_nodup h w)
  intro i j ne z hi hj
  exact ne ((componentList_index h w i z hi).symm.trans (componentList_index h w j z hj))

theorem rectList_length {I : Type} (h w : I → Nat) (is : List I) :
    (rectList h w is).length = (is.map (fun i => h i * w i)).sum := by
  unfold rectList
  rw [List.length_flatMap]
  simp only [componentList_length]

theorem rectStrategy_area_bound {I : Type} (h w : I → Nat) (is : List I) (nd : is.Nodup)
    (n : Nat) (win : rectStrategy h w n) :
    (is.map (fun i => h i * w i)).sum ≤ 3^n := by
  rw [← rectList_length]
  apply edgeWin_list_bound (rectAns (h := h) (w := w)) _ n (fun _ => True)
    ((rectEdgeBridge h w n).mpr win) _ (rectList_nodup h w is nd)
  · intro x hx; trivial
  · intro q e
    unfold rectAns answer bit
    split <;> split <;> omega

theorem rectStrategy_area_reject {I : Type} (h w : I → Nat) (is : List I) (nd : is.Nodup)
    (n : Nat) (tooMany : 3^n < (is.map (fun i => h i * w i)).sum) :
    ¬ rectStrategy h w n :=
  fun win => Nat.not_lt_of_ge (rectStrategy_area_bound h w is nd n win) tooMany

#print axioms rectStrategy_area_bound
#print axioms rectStrategy_area_reject
end QGTUpper
