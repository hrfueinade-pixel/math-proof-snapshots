import AdjShapes
namespace RowParity

def shapeOptionsCached : Nat → Nat → List (List ICell)
  | 0,k => if k=0 then [[]] else []
  | w+1,k => if k<w+1 then [] else
    let a := shapeOptionsCached w (k-1)
    let b := shapeOptionsCached w (k-2)
    let c := shapeOptionsCached w (k-3)
    (colChoices w).flatMap fun col =>
      if col.length+w≤k then
        let tails := if col.length=1 then a else if col.length=2 then b else c
        (tails.filter (fun s => w==0 || col.any (fun a=>s.any (fun b=>decide (b.1=(w-1:Nat) ∧ b.2=a.2))))).map (fun s=>col++s)
      else []

theorem colChoice_len (x : Nat) (c : List ICell) (h : c∈colChoices x) :
    1≤c.length ∧ c.length≤3 := by
  have h0:=List.mem_filter.mp h
  have h1:=mem_subsets_sublist (columnCells x) c h0.1
  have h2:=h1.length_le
  have h3 : c≠[] := by
    intro he; rw [he] at h0; simp at h0
  simp [columnCells] at h2
  exact ⟨List.length_pos_iff.mpr h3,h2⟩

theorem cached_eq (w k : Nat) : shapeOptionsCached w k=shapeOptionsAdj w k := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
    simp only [shapeOptionsCached,shapeOptionsAdj]
    by_cases h : k<w+1
    · rw [if_pos h]
      symm
      apply List.flatMap_eq_nil_iff.mpr
      intro col hc
      have hlen := (colChoice_len w col hc).1
      rw [if_neg (by omega : ¬col.length+w≤k)]
    · rw [if_neg h]
      unfold List.flatMap
      congr 1
      apply List.map_congr_left
      intro col hc
      by_cases hk : col.length+w≤k
      · simp only [hk,if_true]
        have hl := colChoice_len w col hc
        by_cases h1 : col.length=1
        · simp [h1,ih]
        · by_cases h2 : col.length=2
          · simp [h1,h2,ih]
          · have h3 : col.length=3 := by omega
            simp [h3,ih]
      · simp [hk]

def shapesCached (n : Nat) : List (List ICell) :=
  (shapeOptionsCached (n-2) n).filter (fun s=>s.any (fun c=>decide (c.2=0)) && connectedReach s)

theorem shapesCached_eq (n : Nat) : shapesCached n=shapesAdj n := by
  simp [shapesCached,shapesAdj,cached_eq]

#print axioms shapesCached_eq
end RowParity
