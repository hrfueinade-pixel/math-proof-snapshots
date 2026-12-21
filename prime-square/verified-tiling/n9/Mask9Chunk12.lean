import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_12 : List MaskRep := [⟨[(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 [.node 1 [.node 8 [.node 19 [.node 12 [],.node 12 []],.node 16 []],.node 8 [.node 25 [.node 11 [],.node 11 []],.node 16 []]],.node 1 [.node 10 [],.node 10 []],.node 8 [.node 7 [],.node 7 []],.node 8 [.node 7 [],.node 7 []]]⟩,⟨[(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(1,0),(1,1),(0,0)],.node 0 [.node 18 [],.node 54 [],.node 2 [],.node 6 []]⟩,⟨[(6,1),(5,1),(4,1),(3,0),(3,1),(2,0),(1,0),(0,0),(0,1)],.node 0 [.node 36 [],.node 9 [],.node 36 [],.node 4 [],.node 1 [],.node 4 []]⟩,⟨[(6,1),(5,1),(4,1),(3,0),(3,1),(2,0),(1,0),(1,1),(0,1)],.node 0 [.node 18 [],.node 36 [],.node 2 [],.node 4 []]⟩]
theorem ok9_12 : (reps9_12).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_12
end GeneratedMask
