import PrimeParityTiling
import PrimeParityD4
import PrimeParityEnergy
namespace ParityCenter
structure Matrix2 where
  a : Int
  b : Int
  c : Int
  d : Int
def Placement.lin (g : Placement) (z : IPoint) : IPoint :=
  (signed g.negX (if g.swap then z.2 else z.1),
   signed g.negY (if g.swap then z.1 else z.2))

def Placement.mat (g : Placement) : Matrix2 :=
  if g.swap then ⟨0,signed g.negX 1,signed g.negY 1,0⟩
  else ⟨signed g.negX 1,0,0,signed g.negY 1⟩
def Matrix2.add (p q : Matrix2) : Matrix2 :=
  ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def matrixSum : List Placement → Matrix2
  | [] => ⟨0,0,0,0⟩
  | g::gs => g.mat.add (matrixSum gs)
def vecSum : List IPoint → IPoint
  | [] => (0,0)
  | p::ps => (p.1+(vecSum ps).1,p.2+(vecSum ps).2)
def Matrix2.act (M : Matrix2) (z : IPoint) : IPoint :=
  (M.a*z.1+M.b*z.2,M.c*z.1+M.d*z.2)
theorem matLin (g : Placement) (z : IPoint) : g.mat.act z=g.lin z := by
  rcases g with ⟨s,nx,ny,tx,ty⟩
  cases s <;> cases nx <;> cases ny <;> simp [Placement.mat,Placement.lin,Matrix2.act,signed]
theorem matrixSumAct (gs : List Placement) (z : IPoint) :
    (matrixSum gs).act z=vecSum (gs.map (fun g => g.lin z)) := by
  induction gs with
  | nil => simp [matrixSum, Matrix2.act,vecSum]
  | cons g gs ih =>
    rw [List.map_cons,vecSum,←matLin,←ih]
    simp only [matrixSum, Matrix2.add,Matrix2.act,Int.add_mul]
    apply Prod.ext <;> omega
theorem matrixParity (gs : List Placement) :
    let M := matrixSum gs
    M.a%2=M.d%2 ∧ M.b%2=M.c%2 ∧ (M.a+M.b)%2=(gs.length : Int)%2 := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    rcases g with ⟨s,nx,ny,tx,ty⟩
    cases s <;> cases nx <;> cases ny <;>
      simp [matrixSum,Matrix2.add,Placement.mat,signed] at * <;> omega

theorem matrixDetOdd (gs : List Placement) (h : gs.length%2=1) :
    let M := matrixSum gs
    (M.a*M.d-M.b*M.c)%2=1 := by
  have hp := matrixParity gs
  dsimp at hp ⊢
  rcases hp with ⟨ha,hb,hc⟩
  have hn : ((gs.length : Nat) : Int)%2=1 := by omega
  have h1 := Int.mul_emod (matrixSum gs).a (matrixSum gs).d 2
  have h2 := Int.mul_emod (matrixSum gs).b (matrixSum gs).c 2
  rw [←ha] at h1
  rw [←hb] at h2
  have hA : (matrixSum gs).a%2=0 ∨ (matrixSum gs).a%2=1 := by omega
  have hB : (matrixSum gs).b%2=0 ∨ (matrixSum gs).b%2=1 := by omega
  rcases hA with hA|hA <;> rcases hB with hB|hB <;> simp [hA,hB] at h1 h2 <;> omega

theorem Matrix2.nonzeroDetInjective (M : Matrix2) (z : IPoint)
    (hdet : M.a*M.d-M.b*M.c≠0) (hz : M.act z=(0,0)) : z=(0,0) := by
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  simp only [Matrix2.act] at hx hy
  have hxD := congrArg (fun t : Int => M.d*t) hx
  have hyB := congrArg (fun t : Int => M.b*t) hy
  have hxC := congrArg (fun t : Int => M.c*t) hx
  have hyA := congrArg (fun t : Int => M.a*t) hy
  have h1 : (M.a*M.d-M.b*M.c)*z.1=0 := by
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_zero,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at *
    omega
  have h2 : (M.a*M.d-M.b*M.c)*z.2=0 := by
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_zero,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at *
    omega
  have h1' := (Int.mul_eq_zero.mp h1).resolve_left hdet
  have h2' := (Int.mul_eq_zero.mp h2).resolve_left hdet
  exact Prod.ext h1' h2'

/-- Odd number of signed coordinate permutations of one integer vector
    can sum to zero only if the vector was zero. -/
theorem oddD4ZeroSum (gs : List Placement) (hodd : gs.length%2=1) (z : IPoint)
    (hz : vecSum (gs.map (fun g => g.lin z))=(0,0)) : z=(0,0) := by
  have hd := matrixDetOdd gs hodd
  apply Matrix2.nonzeroDetInjective (matrixSum gs) z
  · omega
  · rw [matrixSumAct,hz]
#print axioms oddD4ZeroSum
end ParityCenter

namespace ParityCenter
def doubled (p : IPoint) : IPoint := (2*p.1,2*p.2)
def subVec (p q : IPoint) : IPoint := (p.1-q.1,p.2-q.2)
def Placement.actDouble (g : Placement) (d : IPoint) : IPoint :=
  let e := g.lin d
  (e.1+2*g.tx,e.2+2*g.ty)
theorem deviationTransport (g : Placement) (c d : IPoint) :
    subVec (g.actDouble d) (doubled (g.act c)) = g.lin (subVec d (doubled c)) := by
  rcases g with ⟨s,nx,ny,tx,ty⟩
  cases s <;> cases nx <;> cases ny <;>
    simp [Placement.actDouble,Placement.lin,Placement.act,subVec,signed,doubled] <;>
    omega

theorem vecSumSubtract (ts : List α) (f g : α → IPoint) :
    vecSum (ts.map (fun t => subVec (f t) (g t))) =
      subVec (vecSum (ts.map f)) (vecSum (ts.map g)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,vecSum]
    rw [ih]
    simp [subVec]
    omega

/-- Given the four centered marginal permutation sums, the prototype
    ordinary and doubled diagonal centers must coincide. -/
theorem oddD4CenterAlignment (gs : List Placement) (hodd : gs.length%2=1)
    (c d : IPoint)
    (hc : vecSum (gs.map (fun g => doubled (g.act c))) =
      vecSum (gs.map (fun g => g.actDouble d))) :
    d=doubled c := by
  have hz : vecSum (gs.map (fun g => g.lin (subVec d (doubled c)))) = (0,0) := by
    simp only [←deviationTransport]
    rw [vecSumSubtract, hc]
    simp [subVec]
  have h := oddD4ZeroSum gs hodd _ hz
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [subVec] at h1 h2
  apply Prod.ext <;> omega

/-- The doubled diagonal center is integral even when the two parity
    lines intersect at a half-integer. -/
def splitLine (c d : IPoint) (f : Form) (k : Int) : Bool :=
    match f with
      | .X => decide (c.1=k)
      | .Y => decide (c.2=k)
      | .U => decide (d.1+d.2=2*k)
      | .V => decide (d.1-d.2=2*k)

def SplitCentered (cells : List IPoint) (c d : IPoint) : Prop :=
  ∀ f k, hits (line f k) cells % 2 = if splitLine c d f k then 1 else 0

theorem splitAligned (cells : List IPoint) (c d : IPoint)
    (hs : SplitCentered cells c d) (ha : d=doubled c) : Aligned cells c := by
  intro f k
  have h := hs f k
  rw [ha] at h
  cases f <;> simp [line,Form.eval,doubled,splitLine] at * <;> split at h <;> split <;> omega

#print axioms oddD4CenterAlignment
#print axioms splitAligned
end ParityCenter
namespace ParityCenter
/-- Reduction of the full singleton-parity obstruction to the equality
    of ordinary and diagonal center sums in a partition. -/
theorem no_split_d4_tiling_with_equal_sums {τ : Type}
    (n : Nat) (hn : 1<n) (odd : n%2=1)
    (proto : List IPoint) (c d : IPoint) (hproto : SplitCentered proto c d)
    (tiles : List τ) (cells : τ → List Point) (placement : τ → Placement)
    (len : tiles.length = n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t ∈ tiles,
      ((cells t).map asIntPoint).Perm (proto.map (placement t).act))
    (hs : vecSum ((tiles.map placement).map (fun g => doubled (g.act c))) =
       vecSum ((tiles.map placement).map (fun g => g.actDouble d))) : False := by
  have ha := oddD4CenterAlignment (tiles.map placement) (by simpa [len] using odd) c d hs
  exact no_aligned_d4_tiling n hn odd proto c (splitAligned proto c d hproto ha)
    tiles cells placement len partition copies
#print axioms no_split_d4_tiling_with_equal_sums
end ParityCenter
