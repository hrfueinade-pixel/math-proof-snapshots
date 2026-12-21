import DPShapes
import BoxSearch
import MinCover
namespace RowParity
open FiniteCover

theorem no_box_width_two (n : Nat) (hn : 3≤n)
    (checked : (shapesDP n).all (fun s=> !(searchMin (candidatesBox n s) n (iboard n)))=true)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-3:Nat))
    (bound : ∀ c∈proto, 0≤c.1 ∧ c.1<(n-2:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two n hn proto size distinct conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapesAdj_complete n z nd sz co bd cols zy
  have hs' : s∈shapesDP n := by simpa [shapesDP_eq n (by omega)] using hs
  have hz : ∃ a∈s,a.1=0 := by
    obtain ⟨a,ha,hax⟩ := cols 0 (by omega)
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
  have nonneg : ∀ a∈s,0≤a.1 ∧ 0≤a.2 := by
    intro a ha
    have hh:=bd a (p.mem_iff.mpr ha)
    exact ⟨hh.1,hh.2.2.1⟩
  have win := tiling_implies_boxSearch n s hz hy nonneg tiles cells
    (fun t=>(place t).shiftSourceY k) len partition actual
  have lost := List.all_eq_true.mp checked s hs'
  rw [win] at lost
  simp at lost

#print axioms no_box_width_two
end RowParity
