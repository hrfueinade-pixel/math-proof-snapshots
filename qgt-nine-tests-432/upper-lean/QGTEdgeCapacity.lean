import QGTEdgeTransport
namespace QGTUpper
theorem ndFilter {E : Type} (f : E → Bool) (xs : List E) (nd : xs.Nodup) :
    (xs.filter f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    by_cases h : f a = true
    · rw [List.filter_cons,if_pos h,List.nodup_cons]
      exact ⟨fun hm => nd.1 (List.mem_filter.mp hm).1, ih nd.2⟩
    · rw [List.filter_cons,if_neg h]
      exact ih nd.2

theorem length_partition_three {E : Type} (f : E → Nat) (bounded : ∀ x, f x < 3)
    (xs : List E) :
    xs.length = (xs.filter (fun x => f x == 0)).length +
      (xs.filter (fun x => f x == 1)).length +
      (xs.filter (fun x => f x == 2)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h : f a = 0 ∨ f a = 1 ∨ f a = 2 := by have := bounded a; omega
    rcases h with h|h|h <;> simp only [List.filter_cons,h,Nat.beq_refl,if_true,
      Nat.reduceBEq,Bool.false_eq_true,if_false,List.length_cons] <;> omega

theorem edgeWin_list_bound {E Q : Type} (ans : Q → E → Nat)
    (bounded : ∀ q x, ans q x < 3) (n : Nat) (P : E → Prop)
    (win : EdgeWin ans P n) (xs : List E) (nd : xs.Nodup)
    (valid : ∀ x, x ∈ xs → P x) : xs.length ≤ 3^n := by
  induction n generalizing P xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a xs =>
      cases xs with
      | nil => simp
      | cons b xs =>
        have eq := win a b (valid a (by simp)) (valid b (by simp))
        have ha := (List.nodup_cons.mp nd).1
        exact False.elim (ha (by simp [eq]))
  | succ n ih =>
    rcases win with ⟨q,h⟩
    have b (j : Nat) (hj : j < 3) :
        (xs.filter (fun x => ans q x == j)).length ≤ 3^n := by
      apply ih (fun x => P x ∧ ans q x = j) (h j hj)
      · exact ndFilter _ _ nd
      · intro x hx
        have hm := List.mem_filter.mp hx
        exact ⟨valid x hm.1, by simpa using hm.2⟩
    have b0 := b 0 (by decide)
    have b1 := b 1 (by decide)
    have b2 := b 2 (by decide)
    have part := length_partition_three (ans q) (bounded q) xs
    rw [Nat.pow_succ]
    omega

#print axioms edgeWin_list_bound
end QGTUpper
