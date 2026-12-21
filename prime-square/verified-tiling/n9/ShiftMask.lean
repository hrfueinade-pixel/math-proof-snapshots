import MaskOrbit
namespace FiniteCover

theorem mask_shift_map (s : List Nat) (d : Nat) :
    maskOf (s.map (fun a=>a+d)) = maskOf s <<< d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftLeft]
  by_cases hi : d≤i
  · rw [show decide (i≥d)=true from decide_eq_true hi, Bool.true_and]
    cases h1 : (maskOf (s.map (fun a=>a+d))).testBit i <;>
      cases h2 : (maskOf s).testBit (i-d) <;> try rfl
    · have hs := (mask_bit s (i-d)).mp h2
      have hm : i∈s.map (fun a=>a+d) := List.mem_map.mpr ⟨i-d,hs,by omega⟩
      rw [(mask_bit _ _).mpr hm] at h1
      contradiction
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp ((mask_bit _ _).mp h1)
      have hh : i-d=a := by omega
      rw [(mask_bit _ _).mpr (hh ▸ ha)] at h2
      contradiction
  · rw [show decide (i≥d)=false from decide_eq_false hi, Bool.false_and]
    cases h1 : (maskOf (s.map (fun a=>a+d))).testBit i
    · rfl
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp ((mask_bit _ _).mp h1)
      omega
end FiniteCover
namespace RowParity
open FiniteCover

def basePlacement (s : List ICell) (sw fx fy : Bool) : FullPlacement :=
  ⟨sw,⟨fx,fy,
    if fx then (if sw then maxCoord Prod.snd s else maxCoord Prod.fst s : Nat) else 0,
    if fy then (if sw then maxCoord Prod.fst s else maxCoord Prod.snd s : Nat) else 0⟩⟩

theorem base_nonneg (s : List ICell) (sw fx fy : Bool) (a : ICell) (ha : a∈s)
    (nn : ∀ a∈s,0≤a.1 ∧ 0≤a.2) :
    0≤((basePlacement s sw fx fy).act a).1 ∧ 0≤((basePlacement s sw fx fy).act a).2 := by
  have h1:=maxCoord_bound Prod.fst s a ha
  have h2:=maxCoord_bound Prod.snd s a ha
  have hh:=nn a ha
  cases sw <;> cases fx <;> cases fy <;>
    simp [basePlacement,FullPlacement.act,AxisPlacement.act,AxisPlacement.row] <;> omega

def shiftMasks (n : Nat) (s : List ICell) : List Nat :=
  dedupMasks ([false,true].flatMap fun sw =>
    [false,true].flatMap fun fx =>
      [false,true].flatMap fun fy =>
        let base := maskOf (s.map (fun a=>cellId n ((basePlacement s sw fx fy).act a)))
        let w := if sw then maxCoord Prod.snd s else maxCoord Prod.fst s
        let h := if sw then maxCoord Prod.fst s else maxCoord Prod.snd s
        (List.range (n-w)).flatMap fun x=>
          (List.range (n-h)).map fun y=>base <<< (n*x+y))

theorem shifted_cellId (n : Nat) (s : List ICell) (sw fx fy : Bool) (a : ICell) (ha : a∈s)
    (nn : ∀ a∈s,0≤a.1 ∧ 0≤a.2) (x y : Nat) :
    let p := basePlacement s sw fx fy
    let q : FullPlacement := ⟨sw,⟨fx,fy,p.axis.tx+x,p.axis.ty+y⟩⟩
    cellId n (q.act a) = cellId n (p.act a) + (n*x+y) := by
  let p := basePlacement s sw fx fy
  have h := base_nonneg s sw fx fy a ha nn
  change cellId n ((⟨sw,⟨fx,fy,p.axis.tx+x,p.axis.ty+y⟩⟩ : FullPlacement).act a) =
    cellId n (p.act a)+(n*x+y)
  have qeq : (⟨sw,⟨fx,fy,p.axis.tx+x,p.axis.ty+y⟩⟩ : FullPlacement).act a =
      ((p.act a).1+x,(p.act a).2+y) := by
    cases sw <;> cases fx <;> cases fy <;>
      simp [p,basePlacement,FullPlacement.act,AxisPlacement.act,AxisPlacement.row] <;> (try constructor) <;> omega
  rw [qeq]
  have hx : 0≤(p.act a).1 := h.1
  have hy : 0≤(p.act a).2 := h.2
  simp [cellId,Int.toNat_add hx (by omega : 0≤(x:Int)),Int.toNat_add hy (by omega : 0≤(y:Int)),Nat.mul_add]
  omega

theorem candidate_shift_mem (n : Nat) (s : List ICell) (p : FullPlacement)
    (nn : ∀ a∈s,0≤a.1 ∧ 0≤a.2)
    (hp : p∈boxPlacements n (maxCoord Prod.fst s) (maxCoord Prod.snd s)) :
    maskOf ((s.map p.act).map (cellId n))∈shiftMasks n s := by
  unfold boxPlacements at hp
  obtain ⟨sw,hsw,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨fx,hfx,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨fy,hfy,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨tx,htx,hp⟩:=List.mem_flatMap.mp hp
  obtain ⟨ty,hty,rfl⟩:=List.mem_map.mp hp
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp htx
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hty
  have he : ((s.map (FullPlacement.act ⟨sw,⟨fx,fy,
      ((if fx then x+(if sw then maxCoord Prod.snd s else maxCoord Prod.fst s) else x):Nat),
      ((if fy then y+(if sw then maxCoord Prod.fst s else maxCoord Prod.snd s) else y):Nat)⟩⟩)).map (cellId n)) =
      (s.map (fun a=>cellId n ((basePlacement s sw fx fy).act a))).map (fun a=>a+(n*x+y)) := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro a ha
    have h := shifted_cellId n s sw fx fy a ha nn x y
    cases sw <;> cases fx <;> cases fy <;>
      simp [basePlacement,FullPlacement.act,AxisPlacement.act,AxisPlacement.row,Function.comp_def,Nat.add_comm,Int.add_comm] at h ⊢ <;> exact h
  rw [he,mask_shift_map]
  unfold shiftMasks
  apply (dedupMasks_mem _ _).mpr
  apply List.mem_flatMap.mpr
  refine ⟨sw,hsw,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fx,hfx,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨fy,hfy,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,?_⟩
  exact List.mem_map.mpr ⟨y,hy,rfl⟩
#print axioms candidate_shift_mem
end RowParity
