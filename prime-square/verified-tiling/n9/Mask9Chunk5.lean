import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_5 : List MaskRep := [⟨[(6,2),(5,2),(4,1),(4,2),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 [.node 27 [],.node 3 []]⟩,⟨[(6,2),(5,2),(4,1),(4,2),(3,1),(2,1),(1,0),(1,1),(0,0)],.node 0 [.node 18 [],.node 27 [],.node 2 [],.node 3 []]⟩,⟨[(6,2),(5,2),(4,1),(4,2),(3,1),(2,0),(2,1),(1,1),(0,1)],.node 0 [.node 27 [],.node 3 []]⟩,⟨[(6,2),(5,2),(4,1),(4,2),(3,1),(2,0),(2,1),(1,0),(0,0)],.node 0 [.node 27 [],.node 3 []]⟩]
theorem ok9_5 : (reps9_5).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_5
end GeneratedMask
