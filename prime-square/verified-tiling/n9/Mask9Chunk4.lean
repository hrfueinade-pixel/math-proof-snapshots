import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_4 : List MaskRep := [⟨[(6,2),(5,2),(4,2),(3,0),(3,1),(3,2),(2,2),(1,2),(0,2)],.node 0 [.node 1 [.node 10 []],.node 7 [.node 8 []]]⟩,⟨[(6,2),(5,2),(4,2),(3,0),(3,1),(3,2),(2,1),(1,1),(0,1)],.node 0 [.node 36 [],.node 4 []]⟩,⟨[(6,2),(5,2),(4,2),(3,0),(3,1),(3,2),(2,0),(1,0),(0,0)],.node 0 [.node 36 [],.node 4 []]⟩,⟨[(6,2),(5,2),(4,1),(4,2),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 9 [],.node 27 [],.node 1 [],.node 3 []]⟩]
theorem ok9_4 : (reps9_4).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_4
end GeneratedMask
