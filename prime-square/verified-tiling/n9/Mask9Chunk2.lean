import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_2 : List MaskRep := [⟨[(6,2),(5,2),(4,2),(3,2),(2,0),(2,1),(2,2),(1,2),(0,2)],.node 0 [.node 1 [.node 10 [],.node 10 []],.node 1 [.node 10 [],.node 10 []],.node 7 [.node 8 [],.node 8 []],.node 7 [.node 8 [],.node 8 []]]⟩,⟨[(6,2),(5,2),(4,2),(3,2),(2,0),(2,1),(2,2),(1,1),(0,1)],.node 0 [.node 45 [],.node 5 []]⟩,⟨[(6,2),(5,2),(4,2),(3,2),(2,0),(2,1),(2,2),(1,0),(0,0)],.node 0 [.node 27 [],.node 45 [],.node 3 [],.node 5 []]⟩,⟨[(6,2),(5,2),(4,2),(3,1),(3,2),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 9 [.node 45 []],.node 36 [],.node 1 [.node 5 []],.node 4 []]⟩]
theorem ok9_2 : (reps9_2).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_2
end GeneratedMask
