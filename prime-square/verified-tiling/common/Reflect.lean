import FinitePlacements
namespace RowParity
def FullPlacement.comp (p q : FullPlacement) : FullPlacement :=
  ⟨xor p.swap q.swap,
    ⟨xor p.axis.flipX (if p.swap then q.axis.flipY else q.axis.flipX),
     xor p.axis.flipY (if p.swap then q.axis.flipX else q.axis.flipY),
     (if p.axis.flipX then -(if p.swap then q.axis.ty else q.axis.tx) else (if p.swap then q.axis.ty else q.axis.tx)) + p.axis.tx,
     (if p.axis.flipY then -(if p.swap then q.axis.tx else q.axis.ty) else (if p.swap then q.axis.tx else q.axis.ty)) + p.axis.ty⟩⟩

theorem FullPlacement.comp_act (p q : FullPlacement) (a : ICell) :
    (p.comp q).act a = p.act (q.act a) := by
  rcases p with ⟨ps,⟨px,py,ptx,pty⟩⟩
  rcases q with ⟨qs,⟨qx,qy,qtx,qty⟩⟩
  cases ps <;> cases px <;> cases py <;> cases qs <;> cases qx <;> cases qy <;>
    simp [FullPlacement.comp,FullPlacement.act,AxisPlacement.act,AxisPlacement.row,xor] <;> constructor <;> omega

theorem transport_copies (s r : List ICell) (q : FullPlacement)
    (eq : s.Perm (r.map q.act))
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) :
    ∀ t∈tiles, ((cells t).map asInt).Perm (r.map ((place t).comp q).act) := by
  intro t ht
  have pe := (copies t ht).trans (eq.map (place t).act)
  rw [List.map_map] at pe
  have he : (place t).act ∘ q.act = ((place t).comp q).act := by funext a; exact (FullPlacement.comp_act _ _ _).symm
  rw [he] at pe
  exact pe
#print axioms FullPlacement.comp_act
#print axioms transport_copies
end RowParity
