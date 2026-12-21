import QGTRectCapacity
namespace QGTUpper
def exH (i : Fin 4) : Nat := [2, 0, 2, 6][i.val]!
def exW (i : Fin 4) : Nat := [3, 7, 3, 0][i.val]!
theorem example_reject : ¬ rectStrategy exH exW 2 := by
  exact rectStrategy_area_reject exH exW (List.ofFn (fun i : Fin 4 => i))
    (ofFn_inj_nodup _ (fun _ _ e => e)) 2 (by decide)
#print axioms example_reject
end QGTUpper
