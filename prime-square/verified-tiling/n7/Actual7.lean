import Orbit7Join
namespace RowParity
open FiniteOrbit
theorem no_width_five_seven (proto : List ICell) (size : proto.length=7) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=4)
    (bound : ∀ c∈proto, 0≤c.1 ∧ c.1<5)
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=7)
    (partition : (tiles.flatMap cells).Perm (square 7))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two 7 (by decide) proto size distinct conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapesAdj_complete 7 z nd sz co bd cols zy
  have actual : ∀ t∈tiles, ((cells t).map asInt).Perm
      (s.map ((place t).shiftSourceY k).act) := by
    intro t ht
    have q := p.map ((place t).shiftSourceY k).act
    change ((proto.map (translateDown k)).map ((place t).shiftSourceY k).act).Perm _ at q
    rw [shift_copies] at q
    exact (copies t ht).trans q
  exact no_tiling7 s hs tiles cells (fun t => (place t).shiftSourceY k) len partition actual
#print axioms no_width_five_seven
end RowParity
