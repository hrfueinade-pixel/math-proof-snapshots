import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_3 : List MaskRep := [⟨[(6,2),(5,2),(4,2),(3,1),(3,2),(2,1),(1,0),(1,1),(0,1)],.node 0 [.node 36 [],.node 4 []]⟩,⟨[(6,2),(5,2),(4,2),(3,1),(3,2),(2,1),(1,0),(1,1),(0,0)],.node 0 [.node 37 [],.node 36 [],.node 13 [],.node 4 []]⟩,⟨[(6,2),(5,2),(4,2),(3,1),(3,2),(2,0),(2,1),(1,1),(0,1)],.node 0 [.node 36 [],.node 4 []]⟩,⟨[(6,2),(5,2),(4,2),(3,1),(3,2),(2,0),(2,1),(1,0),(0,0)],.node 0 [.node 27 [],.node 36 [],.node 3 [],.node 4 []]⟩]
theorem ok9_3 : (reps9_3).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_3
end GeneratedMask
