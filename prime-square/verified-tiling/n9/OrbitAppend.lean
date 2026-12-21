import ShiftOrbit
namespace RowParity
theorem orbitCheck_append (ss tt : List (List ICell)) (rs : List MaskRep) (ws vs : List OrbitWitness)
    (a : orbitCheck ss rs ws=true) (b : orbitCheck tt rs vs=true) :
    orbitCheck (ss++tt) rs (ws++vs)=true := by
  have ha := Bool.and_eq_true_iff.mp a
  have hb := Bool.and_eq_true_iff.mp b
  have la : ss.length=ws.length := of_decide_eq_true ha.1
  have lb : tt.length=vs.length := of_decide_eq_true hb.1
  unfold orbitCheck
  rw [List.zip_append la,List.all_append,ha.2,hb.2]
  simp [la,lb]
#print axioms orbitCheck_append
end RowParity
