import DPShapes
open RowParity
namespace GeneratedStages
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def raw9_24 : List (List ICell) := [[(6,0),(6,1),(6,2),(5,2),(4,2),(3,2),(2,2),(1,2),(0,2)],[(6,0),(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(6,0),(6,1),(6,2),(5,0),(4,0),(3,0),(2,0),(1,0),(0,0)]]
def got9_24 : List (List ICell) := [[(6,0),(6,1),(6,2),(5,2),(4,2),(3,2),(2,2),(1,2),(0,2)],[(6,0),(6,1),(6,2),(5,1),(4,1),(3,1),(2,1),(1,1),(0,1)],[(6,0),(6,1),(6,2),(5,0),(4,0),(3,0),(2,0),(1,0),(0,0)]]
theorem filter9_24_eq : raw9_24.filter (fun s=>s.any (fun c=>decide (c.2=0)) && connectedReach s)=got9_24 := by decide
end GeneratedStages
