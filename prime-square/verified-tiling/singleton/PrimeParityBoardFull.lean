import PrimeParityOddD4
namespace ParityCenter
theorem hits_rectangle_append_left (p : Point → Bool) (l r s : List Nat) :
    hits p (rectangle (l++r) s)=hits p (rectangle l s)+hits p (rectangle r s) := by
  simp [rectangle,List.flatMap_append,hits_append]
theorem hits_rectangle_append_right (p : Point → Bool) (l r s : List Nat) :
    hits p (rectangle l (r++s))=hits p (rectangle l r)+hits p (rectangle l s) := by
  induction l with
  | nil => simp [rectangle,hits]
  | cons a l ih =>
    simp only [rectangle,List.flatMap_cons,List.map_append,hits_append] at *
    omega
theorem squareExtend (p : Point → Bool) (n : Nat) :
    hits p (square (n+1)) = hits p (square n) +
      hits (fun j => p (j,n)) (List.range n) +
      hits (fun j => p (n,j)) (List.range n) + (if p (n,n) then 1 else 0) := by
  unfold square
  rw [List.range_succ,hits_rectangle_append_left,
    hits_rectangle_append_right,hits_rectangle_append_right]
  have h : ∀ l : List Nat, hits p (rectangle l [n]) = hits (fun j => p (j,n)) l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      change hits p ((a,n)::rectangle l [n]) = _
      simp [hits,ih]
  rw [h]
  simp [rectangle,hits_map,hits]
  omega
theorem square_u_parity (n k : Nat) :
    hits (pu k) (square n) % 2 = if k%2=0 ∧ k/2<n then 1 else 0 := by
  induction n with
  | zero => simp [square,rectangle,hits]
  | succ n ih =>
    rw [squareExtend]
    have heq : (fun j => pu k (j,n))=(fun j => pu k (n,j)) := by
      funext j
      simp [pu,Nat.add_comm]
    rw [heq]
    have hstep : pu k (n,n) = decide (2*n=k) := by simp [pu]; omega
    rw [hstep]
    split <;> split <;> split at ih <;> simp_all <;> omega
#print axioms square_u_parity
end ParityCenter

namespace ParityCenter
def vInt (k : Int) (z : Point) : Bool := decide ((z.1:Int)-(z.2:Int)=k)
theorem rangeHitInt (n : Nat) (k : Int) :
    hits (fun j : Nat => decide ((j:Int)=k)) (List.range n) =
      if 0≤k ∧ k<(n:Int) then 1 else 0 := by
  by_cases hk : 0≤k
  · have he : Int.ofNat k.toNat = k := Int.toNat_of_nonneg hk
    rw [←he]
    have eq : (fun j : Nat => decide ((j:Int)=Int.ofNat k.toNat)) =
        (fun j : Nat => decide (j=k.toNat)) := by funext j; congr 1; apply propext; omega
    rw [eq,hits_range_eq]
    split <;> split <;> omega
  · rw [hits_congr_on _ (fun _ => false) _]
    · simp [hits_const_false,hk]
    · intro j hj; simp; omega
theorem square_v_parity (n : Nat) (k : Int) :
    hits (vInt k) (square n) % 2 = if k.natAbs<n ∧ (n-k.natAbs)%2=1 then 1 else 0 := by
  induction n with
  | zero => simp [square,rectangle,hits]
  | succ n ih =>
    rw [squareExtend]
    have h1 : (fun j => vInt k (j,n)) = (fun j : Nat => decide ((j:Int)=k+(n:Int))) := by
      funext j; simp [vInt]; omega
    have h2 : (fun j => vInt k (n,j)) = (fun j : Nat => decide ((j:Int)=(n:Int)-k)) := by
      funext j; simp [vInt]; omega
    rw [h1,h2,rangeHitInt,rangeHitInt]
    have h3 : vInt k (n,n) = decide (k=0) := by simp [vInt]; omega
    rw [h3]
    have ha := Int.natAbs_of_nonneg (a:=k)
    by_cases hk : 0≤k
    · have hab := ha hk
      split <;> split <;> split <;> split <;> split at ih <;> simp_all <;> omega
    · have hab : (k.natAbs : Int) = -k := by omega
      split <;> split <;> split <;> split <;> split at ih <;> simp_all <;> omega
#print axioms square_v_parity
end ParityCenter

namespace ParityCenter
theorem permOfNodupCovered {α : Type} [DecidableEq α] (l r : List α)
    (hn : l.Nodup) (hc : ∀ a ∈ l, a ∈ r) (hl : l.length=r.length) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    have hr : r=[] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    rw [hr]
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    have har := hc a (by simp)
    have hsub : ∀ b ∈ l, b ∈ r.erase a := by
      intro b hb
      have hne : b≠a := by intro e; subst b; contradiction
      exact (List.mem_erase_of_ne hne).mpr (hc b (by simp [hb]))
    have hlen : l.length=(r.erase a).length := by
      rw [List.length_erase_of_mem har]
      simp at hl; omega
    exact (List.Perm.cons a (ih _ ht hsub hlen)).trans (List.perm_cons_erase har).symm
theorem nodupMapInjective {α β : Type} (f : α → β) (l : List α)
    (hi : ∀ a b, f a=f b → a=b) (hn : l.Nodup) : (l.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact hn.imp (fun h e => h (hi _ _ e))
theorem zsumPerm {l r : List Int} (h : l.Perm r) : zsum l=zsum r := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [zsum,ih]
  | swap a b l => simp only [zsum]; omega
  | trans h h' ih ih' => exact ih.trans ih'
theorem zsumScaleShift (l : List Int) (a b : Int) :
    zsum (l.map (fun x => a*x+b))=a*zsum l+(l.length:Int)*b := by
  induction l with
  | nil => simp [zsum]
  | cons x xs ih => simp [zsum,ih,Int.mul_add,Int.add_mul]; omega
theorem affineSum (n : Nat) (a b : Int) :
    zsum ((raw n).map (fun x => a*x+b))=a*zsum (raw n)+(n:Int)*b := by
  rw [zsumScaleShift]
  simp [raw]
#print axioms permOfNodupCovered
end ParityCenter


namespace ParityCenter
def splitEval (c d : IPoint) (f : Form) : Int :=
  match f with
  | .X => 2*c.1
  | .Y => 2*c.2
  | .U => d.1+d.2
  | .V => d.1-d.2
theorem splitLineEval (c d : IPoint) (f : Form) (k : Int) :
    splitLine c d f k=decide (splitEval c d f=2*k) := by
  cases f <;> simp [splitLine,splitEval] <;> omega

theorem splitTransportForm (g : Placement) (f : Form) (c d : IPoint) :
    ∃ (f' : Form) (neg : Bool) (offset : Int),
      (∀ z : IPoint, f.eval (g.act z)=signed neg (f'.eval z)+offset) ∧
      splitEval (g.act c) (g.actDouble d) f = signed neg (splitEval c d f')+2*offset := by
  rcases g with ⟨s,nx,ny,tx,ty⟩
  cases f <;> cases s <;> cases nx <;> cases ny
  · refine ⟨.X,false,tx,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.X,false,tx,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.X,true,tx,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.X,true,tx,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.Y,false,tx,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.Y,false,tx,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.Y,true,tx,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.Y,true,tx,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.Y,false,ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.Y,true,ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.Y,false,ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.Y,true,ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.X,false,ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.X,true,ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.X,false,ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.X,true,ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.U,false,tx+ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.V,false,tx+ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.V,true,tx+ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.U,true,tx+ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.U,false,tx+ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.V,true,tx+ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.V,false,tx+ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.U,true,tx+ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.V,false,tx-ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.U,false,tx-ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.U,true,tx-ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.V,true,tx-ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.V,true,tx-ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.U,false,tx-ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.U,true,tx-ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega
  · refine ⟨.V,false,tx-ty,?_,?_⟩
    · intro z; simp [Form.eval,Placement.act,signed] <;> omega
    · simp [splitEval,Placement.actDouble,Placement.lin,Placement.act,signed]; omega

theorem splitTransport (cells : List IPoint) (c d : IPoint) (g : Placement)
    (hs : SplitCentered cells c d) :
    SplitCentered (cells.map g.act) (g.act c) (g.actDouble d) := by
  intro f k
  obtain ⟨f',neg,offset,h,h'⟩ := splitTransportForm g f c d
  let k' := signed neg (k-offset)
  have eq (z : IPoint) : line f k (g.act z)=line f' k' z := by
    simp only [line,h]
    cases neg <;> simp [signed,k'] <;> omega
  have e : splitLine (g.act c) (g.actDouble d) f k = splitLine c d f' k' := by
    rw [splitLineEval,splitLineEval,h']
    cases neg <;> simp [signed,k'] <;> omega
  rw [hits_map,funext eq,e]
  exact hs f' k'
#print axioms splitTransport
end ParityCenter
