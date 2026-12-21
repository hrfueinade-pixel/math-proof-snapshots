import FinitePlacements
namespace RowParity
theorem row_nodup (x : Nat) (ys : List Nat) (nd : ys.Nodup) :
    (ys.map (fun y=> (x,y))).Nodup := by
  exact List.Pairwise.map _ (fun a b h he=>h (congrArg Prod.snd he)) nd

theorem rect_nodup (xs ys : List Nat) (nx : xs.Nodup) (ny : ys.Nodup) :
    (xs.flatMap (fun x=>ys.map (fun y=>(x,y)))).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hnx:=List.nodup_cons.mp nx
    simp only [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨row_nodup x ys ny, ih hnx.2, ?_⟩
    intro a ha b hb hEq
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp ha
    obtain ⟨xx,hxx,hxb⟩:=List.mem_flatMap.mp hb
    obtain ⟨yy,hyy,rfl⟩:=List.mem_map.mp hxb
    have hh : x=xx := congrArg Prod.fst hEq
    exact hnx.1 (hh ▸ hxx)

theorem iboard_nodup (n : Nat) : (iboard n).Nodup := by
  unfold iboard square
  refine List.Pairwise.map asInt ?_ (rect_nodup _ _ List.nodup_range List.nodup_range)
  · intro a b h he
    apply h
    exact Prod.ext (by have hh:=congrArg Prod.fst he; simp [asInt] at hh; omega)
      (by have hh:=congrArg Prod.snd he; simp [asInt] at hh; omega)

#print axioms iboard_nodup
end RowParity
