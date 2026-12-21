import Small5
import ShapesEq5
namespace RowParity
open FiniteCover FiniteSmall
theorem all5_actual (s : List ICell) (hs : s∈shapes 5)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (len : tiles.length=5)
    (partition : (tiles.flatMap cells).Perm (square 5))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) : False := by
  have hn : (iboard 5).Nodup := by decide
  have ht := tiling_implies_search 5 s zeroX zeroY hn tiles cells place len partition copies
  rw [shapes5_eq] at hs
  have hf := all5_false s (show s∈shapes5 from hs)
  rw [hf] at ht
  contradiction
#print axioms all5_actual
end RowParity

namespace RowParity
theorem no_width_three_five (proto : List ICell) (size : proto.length=5) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=2)
    (bound : ∀ c∈proto, 0≤c.1 ∧ c.1<3)
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=5)
    (partition : (tiles.flatMap cells).Perm (square 5))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two 5 (by decide) proto size distinct conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapes_complete 5 z nd sz co bd cols zy
  have hz : ∃ a∈s,a.1=0 := by
    obtain ⟨a,ha,hax⟩ := cols 0 (by decide)
    exact ⟨a,p.mem_iff.mp ha,by simpa using hax⟩
  obtain ⟨b,hb,hby⟩ := zy
  have hy : ∃ b∈s,b.2=0 := ⟨b,p.mem_iff.mp hb,hby⟩
  have actual : ∀ t∈tiles, ((cells t).map asInt).Perm
      (s.map ((place t).shiftSourceY k).act) := by
    intro t ht
    have q := p.map ((place t).shiftSourceY k).act
    change ((proto.map (translateDown k)).map ((place t).shiftSourceY k).act).Perm _ at q
    rw [shift_copies] at q
    exact (copies t ht).trans q
  exact all5_actual s hs hz hy tiles cells (fun t => (place t).shiftSourceY k) len partition actual
#print axioms no_width_three_five
end RowParity
