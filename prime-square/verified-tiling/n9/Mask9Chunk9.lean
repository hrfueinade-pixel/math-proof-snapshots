import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_9 : List MaskRep := [⟨[(6,1),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(1,2),(0,1)],.node 0 []⟩,⟨[(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,1),(0,0),(0,1)],.node 0 [.node 9 [],.node 1 []]⟩,⟨[(6,1),(5,1),(4,1),(3,1),(2,1),(2,2),(1,0),(1,1),(0,1)],.node 0 []⟩,⟨[(6,1),(5,1),(4,1),(3,1),(2,0),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 9 [],.node 10 [.node 37 [],.node 2 [],.node 2 []],.node 46 [.node 19 [],.node 39 [],.node 57 []],.node 1 [],.node 8 [.node 16 [.node 43 []],.node 17 [],.node 7 []],.node 8 [.node 16 [],.node 17 [],.node 7 []]]⟩]
theorem ok9_9 : (reps9_9).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_9
end GeneratedMask
