import BoardNodup
namespace RowParity
open FiniteCover

def maxCoord (f : ICell→Int) : List ICell→Nat
  | [] => 0
  | a::s => max (f a).toNat (maxCoord f s)

theorem maxCoord_bound (f : ICell→Int) (s : List ICell) (a : ICell) (ha : a∈s) :
    f a≤(maxCoord f s:Int) := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    simp only [maxCoord]
    rcases List.mem_cons.mp ha with rfl|ha
    · have h : f a≤(f a).toNat := by omega
      have hm := Nat.le_max_left (f a).toNat (maxCoord f s)
      omega
    · have hh := ih ha
      have hm := Nat.le_max_right (f b).toNat (maxCoord f s)
      omega

theorem maxCoord_attained (f : ICell→Int) (s : List ICell) (ne : s≠[])
    (nn : ∀ a∈s,0≤f a) : ∃ a∈s,f a=(maxCoord f s:Int) := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases h : s=[]
    · subst s
      refine ⟨a,by simp,?_⟩
      have ha:=nn a (by simp)
      simp [maxCoord,Int.toNat_of_nonneg ha]
    · obtain ⟨b,hb,hmax⟩ := ih h (fun b hb=>nn b (by simp [hb]))
      by_cases hle : (f a).toNat≤maxCoord f s
      · refine ⟨b,by simp [hb],?_⟩
        simp [maxCoord,Nat.max_eq_right hle,hmax]
      · refine ⟨a,by simp,?_⟩
        have ha:=nn a (by simp)
        have hr : maxCoord f s≤(f a).toNat := by omega
        simp [maxCoord,Nat.max_eq_left hr,Int.toNat_of_nonneg ha]

def boxOffsets (n w : Nat) (flip : Bool) : List Int :=
  (List.range (n-w)).map fun t=>((if flip then t+w else t):Nat)

theorem boxOffset_mem (n w : Nat) (flip : Bool) (t : Int)
    (h0 : 0≤(if flip then -(0:Int) else 0)+t ∧ (if flip then -(0:Int) else 0)+t<n)
    (hw : 0≤(if flip then -(w:Int) else w)+t ∧ (if flip then -(w:Int) else w)+t<n) :
    t∈boxOffsets n w flip := by
  cases flip
  · simp [boxOffsets] at *
    exact ⟨t.toNat,by omega,by omega⟩
  · simp [boxOffsets] at *
    exact ⟨(t-(w:Int)).toNat,by omega,by omega⟩

def boxPlacements (n a b : Nat) : List FullPlacement :=
  [false,true].flatMap fun sw =>
    [false,true].flatMap fun fx =>
      [false,true].flatMap fun fy =>
        (boxOffsets n (if sw then b else a) fx).flatMap fun x =>
          (boxOffsets n (if sw then a else b) fy).map fun y=>⟨sw,⟨fx,fy,x,y⟩⟩

def candidatesBox (n : Nat) (s : List ICell) : List (List ICell) :=
  (boxPlacements n (maxCoord Prod.fst s) (maxCoord Prod.snd s)).map (fun p=>s.map p.act)

theorem candidateBox_mem (n : Nat) (s : List ICell) (p : FullPlacement)
    (zeroX : ∃ a∈s,a.1=0) (zeroY : ∃ a∈s,a.2=0)
    (nonneg : ∀ a∈s,0≤a.1 ∧ 0≤a.2)
    (inside : ∀ a∈s.map p.act,a∈iboard n) :
    s.map p.act∈candidatesBox n s := by
  obtain ⟨a,ha,hax⟩ := zeroX
  obtain ⟨b,hb,hby⟩ := zeroY
  have ne : s≠[] := by intro h; rw [h] at ha; simp at ha
  obtain ⟨c,hc,hcx⟩ := maxCoord_attained Prod.fst s ne (fun a ha=>(nonneg a ha).1)
  obtain ⟨d,hd,hdy⟩ := maxCoord_attained Prod.snd s ne (fun a ha=>(nonneg a ha).2)
  have ba := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have bb := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
  have bc := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  have bd := iboard_bound n _ (inside _ (List.mem_map.mpr ⟨d,hd,rfl⟩))
  have hx : p.axis.tx∈boxOffsets n (if p.swap then maxCoord Prod.snd s else maxCoord Prod.fst s) p.axis.flipX := by
    apply boxOffset_mem
    · cases h:p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hax,hby] at ba bb <;> omega
    · cases h:p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hcx,hdy] at bc bd ⊢
      · exact ⟨bc.1,bc.2.1⟩
      · exact ⟨bd.1,bd.2.1⟩
  have hy : p.axis.ty∈boxOffsets n (if p.swap then maxCoord Prod.fst s else maxCoord Prod.snd s) p.axis.flipY := by
    apply boxOffset_mem
    · cases h:p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hax,hby] at ba bb <;> omega
    · cases h:p.swap <;> simp [FullPlacement.act,AxisPlacement.act,AxisPlacement.row,h,hcx,hdy] at bc bd ⊢
      · exact bd.2.2
      · exact bc.2.2
  apply List.mem_map.mpr
  refine ⟨p,?_,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.swap,by cases p.swap <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.axis.flipX,by cases p.axis.flipX <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.axis.flipY,by cases p.axis.flipY <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.axis.tx,hx,?_⟩
  apply List.mem_map.mpr
  exact ⟨p.axis.ty,hy,by cases p; cases ‹AxisPlacement›; rfl⟩

#print axioms candidateBox_mem
end RowParity
