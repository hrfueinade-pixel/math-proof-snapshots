import ShiftOrbit
open RowParity FiniteCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace GeneratedMask
def reps9_19 : List MaskRep := [⟨[(6,0),(6,1),(5,1),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],.node 0 [.node 9 [],.node 46 [.node 39 [],.node 48 []],.node 1 [],.node 7 [.node 16 [.node 11 []],.node 17 []]]⟩]
theorem ok9_19 : (reps9_19).all (verifyShiftRep 9)=true := by decide
#print axioms ok9_19
end GeneratedMask
