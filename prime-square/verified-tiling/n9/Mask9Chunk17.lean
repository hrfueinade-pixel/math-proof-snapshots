import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_17 : List MaskRep := [⟨[(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 9 [],.node 1 []]⟩,⟨[(6,1),(5,1),(5,2),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 []⟩,⟨[(6,1),(5,0),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 9 [],.node 72 [.node 64 [.node 10 [],.node 65 []],.node 63 [],.node 73 []],.node 1 [.node 19 [],.node 8 []],.node 1 [],.node 8 [.node 16 [.node 25 [],.node 10 []],.node 17 [],.node 7 []],.node 9 [.node 72 [],.node 11 []]]⟩,⟨[(6,1),(5,0),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],.node 0 [.node 1 [.node 8 [.node 19 [.node 12 []]]],.node 8 [.node 7 []]]⟩]
theorem ok9_17 : (reps9_17).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_17
end GeneratedMask
