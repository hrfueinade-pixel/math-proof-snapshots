import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_18 : List MaskRep := [⟨[(6,1),(5,0),(5,1),(4,1),(3,1),(2,1),(1,0),(1,1),(0,0)],.node 0 [.node 18 [],.node 54 [],.node 2 [],.node 6 []]⟩,⟨[(6,1),(5,0),(5,1),(4,0),(3,0),(2,0),(1,0),(0,0),(0,1)],.node 0 [.node 54 [.node 72 []],.node 9 [],.node 18 [],.node 6 [.node 8 []],.node 1 [],.node 2 []]⟩,⟨[(6,1),(5,0),(5,1),(4,0),(3,0),(2,0),(1,0),(1,1),(0,1)],.node 0 [.node 18 [],.node 2 []]⟩,⟨[(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 9 [],.node 1 []]⟩]
theorem ok9_18 : (reps9_18).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_18
end GeneratedMask
