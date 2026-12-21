import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_13 : List MaskRep := [⟨[(6,1),(5,1),(4,1),(3,0),(3,1),(2,0),(1,0),(1,1),(0,0)],.node 0 [.node 36 [],.node 36 [],.node 4 [],.node 4 []]⟩,⟨[(6,1),(5,1),(4,1),(3,0),(3,1),(2,0),(2,1),(1,1),(0,1)],.node 0 [.node 1 [.node 10 [],.node 10 []],.node 1 [.node 10 [],.node 10 []],.node 8 [.node 7 [],.node 7 []],.node 8 [.node 7 [],.node 7 []]]⟩,⟨[(6,1),(5,1),(4,1),(3,0),(3,1),(2,0),(2,1),(1,0),(0,0)],.node 0 [.node 36 [],.node 45 [],.node 4 [],.node 5 []]⟩,⟨[(6,1),(5,1),(4,1),(3,0),(3,1),(3,2),(2,1),(1,1),(0,1)],.node 0 []⟩]
theorem ok9_13 : (reps9_13).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_13
end GeneratedMask
