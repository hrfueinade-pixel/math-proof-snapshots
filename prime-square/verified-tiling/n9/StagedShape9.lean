import Stage7
import Filter9_0
import Filter9_1
import Filter9_2
import Filter9_3
import Filter9_4
import Filter9_5
import Filter9_6
import Filter9_7
import Filter9_8
import Filter9_9
import Filter9_10
import Filter9_11
import Filter9_12
import Filter9_13
import Filter9_14
import Filter9_15
import Filter9_16
import Filter9_17
import Filter9_18
import Filter9_19
import Filter9_20
import Filter9_21
import Filter9_22
import Filter9_23
import Filter9_24
open RowParity GeneratedStages
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace GeneratedMask
def shapes9Literal : List (List ICell) := got9_0 ++ got9_1 ++ got9_2 ++ got9_3 ++ got9_4 ++ got9_5 ++ got9_6 ++ got9_7 ++ got9_8 ++ got9_9 ++ got9_10 ++ got9_11 ++ got9_12 ++ got9_13 ++ got9_14 ++ got9_15 ++ got9_16 ++ got9_17 ++ got9_18 ++ got9_19 ++ got9_20 ++ got9_21 ++ got9_22 ++ got9_23 ++ got9_24
theorem raw_eq9 : stage7.2.2 = raw9_0 ++ raw9_1 ++ raw9_2 ++ raw9_3 ++ raw9_4 ++ raw9_5 ++ raw9_6 ++ raw9_7 ++ raw9_8 ++ raw9_9 ++ raw9_10 ++ raw9_11 ++ raw9_12 ++ raw9_13 ++ raw9_14 ++ raw9_15 ++ raw9_16 ++ raw9_17 ++ raw9_18 ++ raw9_19 ++ raw9_20 ++ raw9_21 ++ raw9_22 ++ raw9_23 ++ raw9_24 := by rfl
theorem shapes9_eq : shapesDP 9=shapes9Literal := by
  change (shapeDP 7).2.2.filter (fun s=>s.any (fun c=>decide (c.2=0)) && connectedReach s)=shapes9Literal
  rw [stage7_eq,raw_eq9]
  simp only [List.filter_append,filter9_0_eq,filter9_1_eq,filter9_2_eq,filter9_3_eq,filter9_4_eq,filter9_5_eq,filter9_6_eq,filter9_7_eq,filter9_8_eq,filter9_9_eq,filter9_10_eq,filter9_11_eq,filter9_12_eq,filter9_13_eq,filter9_14_eq,filter9_15_eq,filter9_16_eq,filter9_17_eq,filter9_18_eq,filter9_19_eq,filter9_20_eq,filter9_21_eq,filter9_22_eq,filter9_23_eq,filter9_24_eq,shapes9Literal]
#print axioms shapes9_eq
end GeneratedMask
