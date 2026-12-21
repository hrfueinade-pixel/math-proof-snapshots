import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_1 : List MaskRep := [⟨[(6,2),(5,2),(4,2),(3,2),(2,2),(1,0),(1,1),(1,2),(0,0)],.node 0 [.node 1 [.node 7 []],.node 54 [.node 63 []],.node 2 [.node 8 []],.node 6 [.node 7 []]]⟩,⟨[(6,2),(5,2),(4,2),(3,2),(2,1),(2,2),(1,1),(0,0),(0,1)],.node 0 [.node 28 [],.node 45 [],.node 12 [],.node 5 []]⟩,⟨[(6,2),(5,2),(4,2),(3,2),(2,1),(2,2),(1,0),(1,1),(0,1)],.node 0 [.node 45 [],.node 5 []]⟩,⟨[(6,2),(5,2),(4,2),(3,2),(2,1),(2,2),(1,0),(1,1),(0,0)],.node 0 [.node 28 [],.node 45 [],.node 12 [],.node 5 []]⟩]
theorem ok9_1 : (reps9_1).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_1
end GeneratedMask
