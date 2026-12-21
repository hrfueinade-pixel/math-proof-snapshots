import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_11 : List MaskRep := [⟨[(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 9 [],.node 1 []]⟩,⟨[(6,1),(5,1),(4,1),(3,1),(3,2),(2,1),(1,0),(1,1),(0,1)],.node 0 []⟩,⟨[(6,1),(5,1),(4,1),(3,1),(3,2),(2,0),(2,1),(1,1),(0,1)],.node 0 []⟩,⟨[(6,1),(5,1),(4,1),(3,0),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 9 [],.node 72 [.node 64 [.node 10 [],.node 65 []],.node 63 [],.node 73 []],.node 1 [.node 2 [],.node 8 [.node 16 [.node 25 []]],.node 8 [.node 10 [.node 19 []]]],.node 1 [],.node 8 [.node 16 [.node 25 [],.node 10 []],.node 17 [],.node 7 []],.node 8 [.node 16 [.node 11 []],.node 17 [],.node 7 []]]⟩]
theorem ok9_11 : (reps9_11).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_11
end GeneratedMask
