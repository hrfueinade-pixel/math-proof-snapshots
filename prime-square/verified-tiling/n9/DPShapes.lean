import CachedShapes
namespace RowParity

abbrev ThreeShapes := List (List ICell) × List (List ICell) × List (List ICell)

def appendColumn (w : Nat) (tails : List (List ICell)) (col : List ICell) : List (List ICell) :=
  (tails.filter (fun s => w==0 || col.any (fun a=>s.any (fun b=>decide (b.1=(w-1:Nat) ∧ b.2=a.2))))).map
    (fun s=>col++s)

def dpStep (w e : Nat) (prev : ThreeShapes) : List (List ICell) :=
  (colChoices w).flatMap fun col =>
    if col.length≤e+1 then
      let d := e+1-col.length
      appendColumn w (if d=0 then prev.1 else if d=1 then prev.2.1 else prev.2.2) col
    else []

def shapeDP : Nat → ThreeShapes
  | 0 => ([[]],[],[])
  | w+1 =>
    let p := shapeDP w
    (dpStep w 0 p,dpStep w 1 p,dpStep w 2 p)

theorem dp_correct (w : Nat) :
    (shapeDP w).1=shapeOptionsAdj w w ∧
    (shapeDP w).2.1=shapeOptionsAdj w (w+1) ∧
    (shapeDP w).2.2=shapeOptionsAdj w (w+2) := by
  induction w with
  | zero => simp [shapeDP,shapeOptionsAdj]
  | succ w ih =>
    rcases ih with ⟨h0,h1,h2⟩
    have step (e : Nat) (he : e≤2) :
        dpStep w e (shapeDP w)=shapeOptionsAdj (w+1) (w+1+e) := by
      simp only [dpStep,shapeOptionsAdj]
      unfold List.flatMap
      congr 1
      apply List.map_congr_left
      intro col hc
      have hl:=colChoice_len w col hc
      by_cases h : col.length≤e+1
      · simp only [h,if_true,show col.length+w≤w+1+e by omega]
        let d := e+1-col.length
        have hd : d≤2 := by dsimp [d]; omega
        have hk : w+1+e-col.length=w+d := by dsimp [d]; omega
        rw [hk]
        change appendColumn w (if d=0 then (shapeDP w).1 else if d=1 then (shapeDP w).2.1 else (shapeDP w).2.2) col =
          appendColumn w (shapeOptionsAdj w (w+d)) col
        have hd' : d=0 ∨ d=1 ∨ d=2 := by omega
        rcases hd' with h|h|h <;> simp [h,h0,h1,h2]
      · simp [h,show ¬col.length+w≤w+1+e by omega]
    exact ⟨step 0 (by decide),step 1 (by decide),step 2 (by decide)⟩

def shapesDP (n : Nat) : List (List ICell) :=
  (shapeDP (n-2)).2.2 |>.filter (fun s=>s.any (fun c=>decide (c.2=0)) && connectedReach s)

theorem shapesDP_eq (n : Nat) (hn : 2≤n) : shapesDP n=shapesAdj n := by
  unfold shapesDP shapesAdj
  rw [(dp_correct (n-2)).2.2]
  have he : n-2+2=n := by omega
  rw [he]
#print axioms shapesDP_eq
end RowParity
