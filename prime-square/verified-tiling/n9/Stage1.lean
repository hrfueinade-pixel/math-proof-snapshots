import DPShapes
open RowParity
namespace GeneratedStages
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def stage1 : ThreeShapes := ([[(0,2)],[(0,1)],[(0,0)]],[[(0,1),(0,2)],[(0,0),(0,2)],[(0,0),(0,1)]],[[(0,0),(0,1),(0,2)]])
theorem stage1_eq : shapeDP 1=stage1 := by
  decide
end GeneratedStages
