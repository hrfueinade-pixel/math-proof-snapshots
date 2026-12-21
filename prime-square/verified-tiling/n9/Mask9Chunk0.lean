import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_0 : List MaskRep := [⟨[(6,2),(5,2),(4,2),(3,2),(2,2),(1,2),(0,0),(0,1),(0,2)],.node 0 [.node 9 [.node 10 []],.node 63 [.node 10 [],.node 72 []],.node 63 [.node 72 []],.node 1 [.node 10 []],.node 7 [.node 8 [],.node 10 []],.node 7 [.node 8 []]]⟩,⟨[(6,2),(5,2),(4,2),(3,2),(2,2),(1,1),(1,2),(0,0),(0,1)],.node 0 [.node 9 [.node 19 []],.node 54 [.node 72 []],.node 1 [.node 7 []],.node 6 [.node 8 []]]⟩,⟨[(6,2),(5,2),(4,2),(3,2),(2,2),(1,0),(1,1),(1,2),(0,2)],.node 0 [.node 1 [.node 8 [.node 16 []]],.node 63 [.node 55 []],.node 9 [.node 72 [.node 64 []]],.node 7 [.node 8 []]]⟩,⟨[(6,2),(5,2),(4,2),(3,2),(2,2),(1,0),(1,1),(1,2),(0,1)],.node 0 [.node 54 [],.node 6 []]⟩]
theorem ok9_0 : (reps9_0).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_0
end GeneratedMask
