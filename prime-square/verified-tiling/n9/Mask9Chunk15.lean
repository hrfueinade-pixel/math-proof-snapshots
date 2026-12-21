import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_15 : List MaskRep := [⟨[(6,1),(5,1),(4,0),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 [.node 1 [.node 8 [.node 72 [.node 13 [],.node 63 []],.node 16 []],.node 8 [.node 72 [.node 13 [],.node 63 []],.node 16 []]],.node 1 [.node 10 [],.node 10 []],.node 8 [.node 7 [],.node 7 []],.node 8 [.node 7 [],.node 7 []]]⟩,⟨[(6,1),(5,1),(4,0),(4,1),(3,1),(2,1),(1,0),(1,1),(0,0)],.node 0 [.node 18 [],.node 54 [],.node 2 [],.node 6 []]⟩,⟨[(6,1),(5,1),(4,0),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],.node 0 [.node 1 [.node 10 []],.node 8 [.node 7 []]]⟩,⟨[(6,1),(5,1),(4,0),(4,1),(3,1),(2,0),(2,1),(1,0),(0,0)],.node 0 [.node 27 [],.node 45 [],.node 3 [],.node 5 []]⟩]
theorem ok9_15 : (reps9_15).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_15
end GeneratedMask
