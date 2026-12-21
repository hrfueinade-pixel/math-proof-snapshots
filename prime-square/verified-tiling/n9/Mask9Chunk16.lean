import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_16 : List MaskRep := [⟨[(6,1),(5,1),(4,0),(4,1),(3,0),(2,0),(1,0),(0,0),(0,1)],.node 0 [.node 45 [],.node 9 [],.node 27 [],.node 5 [],.node 1 [],.node 3 []]⟩,⟨[(6,1),(5,1),(4,0),(4,1),(3,0),(2,0),(1,0),(1,1),(0,1)],.node 0 [.node 18 [],.node 27 [],.node 2 [],.node 3 []]⟩,⟨[(6,1),(5,1),(4,0),(4,1),(3,0),(2,0),(1,0),(1,1),(0,0)],.node 0 [.node 45 [],.node 27 [],.node 5 [],.node 3 []]⟩,⟨[(6,1),(5,1),(4,0),(4,1),(3,0),(2,0),(2,1),(1,1),(0,1)],.node 0 [.node 27 [],.node 3 []]⟩]
theorem ok9_16 : (reps9_16).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_16
end GeneratedMask
