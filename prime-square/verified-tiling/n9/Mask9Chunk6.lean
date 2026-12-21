import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_6 : List MaskRep := [⟨[(6,2),(5,2),(4,1),(4,2),(3,0),(3,1),(2,1),(1,1),(0,1)],.node 0 [.node 27 [],.node 3 []]⟩,⟨[(6,2),(5,2),(4,0),(4,1),(4,2),(3,1),(2,1),(1,1),(0,1)],.node 0 [.node 27 [],.node 3 []]⟩,⟨[(6,2),(5,1),(5,2),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 9 [],.node 18 [],.node 1 [],.node 2 []]⟩,⟨[(6,2),(5,1),(5,2),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 [.node 18 [],.node 2 []]⟩]
theorem ok9_6 : (reps9_6).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_6
end GeneratedMask
