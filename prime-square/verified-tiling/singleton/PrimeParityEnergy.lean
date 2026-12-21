import Std.Tactic
namespace ParityCenter
abbrev Pair := Int × Int
def sq (a : Int) : Int := a*a
theorem mulTwo (a : Int) : a*2=a+a := by omega
theorem twoMul (a : Int) : 2*a=a+a := by omega
theorem mulThree (a : Int) : a*3=a+a+a := by omega
theorem threeMul (a : Int) : 3*a=a+a+a := by omega
theorem mulFourGlobal (a : Int) : a*4=a+a+a+a := by omega
theorem mulSix (a : Int) : a*6=a+a+a+a+a+a := by omega
def energyX : List Pair → Int
  | [] => 0
  | p::ps => sq p.1 + energyX ps
def energyY : List Pair → Int
  | [] => 0
  | p::ps => sq p.2 + energyY ps
def dot : List Pair → Int
  | [] => 0
  | p::ps => p.1*p.2 + dot ps
def distance : List Pair → Int
  | [] => 0
  | p::ps => sq (p.1-p.2) + distance ps
def mix (a b : Int) : List Pair → Int
  | [] => 0
  | p::ps => sq (a*p.2-b*p.1) + mix a b ps
theorem sqNonneg (a : Int) : 0 ≤ sq a := by
  unfold sq
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
theorem mixNonneg (a b : Int) (ps : List Pair) : 0 ≤ mix a b ps := by
  induction ps with
  | nil => simp [mix,distance,energyX,energyY,dot]
  | cons p ps ih =>
    simp only [mix]
    have := sqNonneg (a*p.2-b*p.1)
    omega
theorem mixExpand (a b : Int) (ps : List Pair) :
  mix a b ps = sq a * energyY ps + sq b * energyX ps - 2*a*b*dot ps := by
  induction ps with
  | nil => simp [mix,energyX,energyY,dot]
  | cons p ps ih =>
    simp only [mix, ih, energyX, energyY, dot, sq, Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,mulTwo, twoMul,Int.mul_add,Int.add_mul]
    omega
theorem distanceExpand (ps : List Pair) :
  distance ps = energyX ps + energyY ps - 2*dot ps := by
  induction ps with
  | nil => simp [mix,distance,energyX,energyY,dot]
  | cons p ps ih =>
    simp only [distance, energyX, energyY, dot, ih, sq, Int.sub_mul,Int.mul_sub,Int.mul_add]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,mulTwo, twoMul,Int.mul_add,Int.add_mul]
    omega
theorem cauchy (ps : List Pair) (h : 0 < energyX ps) :
  sq (dot ps) ≤ energyX ps * energyY ps := by
  have hm := mixNonneg (energyX ps) (dot ps) ps
  rw [mixExpand] at hm
  simp only [sq, Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at hm
  have he : 0 ≤ energyX ps * (energyX ps * energyY ps - sq (dot ps)) := by
    simp only [sq, Int.mul_sub, Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  have hp : 0 ≤ energyX ps * energyY ps - sq (dot ps) :=
    Int.nonneg_of_mul_nonneg_left (by simpa [Int.mul_comm] using he) h
  omega
theorem exactEnergyObstruction (ps : List Pair) (h : 0 < energyX ps)
    (ratio : energyY ps = 2 * energyX ps) :
    sq (3*energyX ps-distance ps) ≤ 8*sq (energyX ps) := by
  have hc := cauchy ps h
  rw [ratio] at hc
  have e : 3*energyX ps-distance ps = 2*dot ps := by
    rw [distanceExpand,ratio]
    omega
  rw [e]
  simp only [sq,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at *
  omega
#print axioms exactEnergyObstruction
end ParityCenter

namespace ParityCenter
structure Quad where
  x : Int
  y : Int
  u : Int
  v : Int

def squareSum : List Int → Int
  | [] => 0
  | a::as => sq a+squareSum as

theorem squareSumPerm {l r : List Int} (p : l.Perm r) : squareSum l=squareSum r := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [squareSum,ih]
  | swap a b l => simp only [squareSum]; omega
  | trans p q ihp ihq => exact ihp.trans ihq

def pairs : List Quad → List Pair
  | [] => []
  | q::qs => (q.x,q.u+q.v)::(q.y,q.u-q.v)::pairs qs

theorem ordinaryEnergy (qs : List Quad) :
    energyX (pairs qs) = squareSum (qs.map Quad.x)+squareSum (qs.map Quad.y) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [pairs,energyX,List.map_cons,squareSum,ih]
    omega

theorem diagonalEnergy (qs : List Quad) :
    energyY (pairs qs) = 2*squareSum (qs.map Quad.u)+2*squareSum (qs.map Quad.v) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [pairs,energyY,List.map_cons,squareSum,ih,sq,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,mulTwo,twoMul,Int.mul_add,Int.add_mul]
    omega

theorem constantSeparation (qs : List Quad) (r : Int)
    (hr : ∀ q ∈ qs, sq (q.x-(q.u+q.v)) + sq (q.y-(q.u-q.v)) = r) :
    distance (pairs qs) = (qs.length : Int)*r := by
  induction qs with
  | nil => simp [pairs,distance]
  | cons q qs ih =>
    have hc := hr q (by simp)
    have ht := ih (fun a ha => hr a (by simp [ha]))
    simp only [pairs,distance,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,ht]
    omega

/-- Four equal parity profiles and invariant scaled-center displacement
    impose the exact squared energy obstruction. Coordinates x,y are
    doubled centered ordinary centers, u,v the centered diagonal line indices.
    r is four times the squared geometric center displacement. -/
theorem singletonProfileDistance (qs : List Quad) (profile : List Int) (r : Int)
    (hx : (qs.map Quad.x).Perm profile)
    (hy : (qs.map Quad.y).Perm profile)
    (hu : (qs.map Quad.u).Perm profile)
    (hv : (qs.map Quad.v).Perm profile)
    (hp : 0 < squareSum profile)
    (hr : ∀ q ∈ qs, sq (q.x-(q.u+q.v)) + sq (q.y-(q.u-q.v)) = r) :
    sq (6*squareSum profile - (qs.length : Int)*r) ≤ 32*sq (squareSum profile) := by
  have hC := ordinaryEnergy qs
  rw [squareSumPerm hx,squareSumPerm hy] at hC
  have hD := diagonalEnergy qs
  rw [squareSumPerm hu,squareSumPerm hv] at hD
  have hpos : 0 < energyX (pairs qs) := by omega
  have hratio : energyY (pairs qs) = 2*energyX (pairs qs) := by omega
  have h := exactEnergyObstruction (pairs qs) hpos hratio
  rw [constantSeparation qs r hr,hC] at h
  have e : 3*(squareSum profile + squareSum profile) = 6*squareSum profile := by omega
  rw [e] at h
  have hh : 8*sq (squareSum profile + squareSum profile) = 32*sq (squareSum profile) := by
    simp only [sq,Int.mul_add,Int.add_mul]
    omega
  rw [hh] at h
  exact h
#print axioms singletonProfileDistance
end ParityCenter

namespace ParityCenter
def zsum : List Int → Int
  | [] => 0
  | a::as => a + zsum as

theorem zsumAppend (l r : List Int) : zsum (l++r)=zsum l+zsum r := by
  induction l with
  | nil => simp [zsum]
  | cons a l ih => simp [zsum,ih,Int.add_assoc]

theorem sqsumAppend (l r : List Int) : squareSum (l++r)=squareSum l+squareSum r := by
  induction l with
  | nil => simp [squareSum]
  | cons a l ih => simp [squareSum,ih,Int.add_assoc]

def raw (n : Nat) : List Int := (List.range n).map Int.ofNat

theorem rawSucc (n : Nat) : raw (n+1)=raw n++[(n : Int)] := by
  simp [raw,List.range_succ]

theorem rawSum (n : Nat) : 2*zsum (raw n) = (n : Int)*((n : Int)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [rawSucc,zsumAppend]
    simp only [zsum,Int.add_zero,Int.natCast_succ,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul] at *
    omega

theorem rawSquares (n : Nat) : 6*squareSum (raw n) = (n : Int)*((n : Int)-1)*(2*(n : Int)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [rawSucc,sqsumAppend]
    simp only [squareSum,Int.add_zero,Int.natCast_succ,sq,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul] at *
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,mulTwo,twoMul,mulThree,threeMul,mulFourGlobal,mulSix,Int.mul_add,Int.add_mul] at *
    omega

theorem centeredSquaresExpand (l : List Int) (a : Int) :
  squareSum (l.map (fun x => 2*x-a)) =
      4*squareSum l - 4*a*zsum l + (l.length : Int)*sq a := by
  induction l with
  | nil => simp [squareSum,zsum]
  | cons x xs ih =>
    simp only [List.map_cons,squareSum,zsum,List.length_cons,Int.natCast_succ,ih,sq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.one_mul]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,mulTwo,twoMul,Int.mul_add,Int.add_mul]
    -- normalize the factor 4 as repeated addition
    have mulFour (b : Int) : b*4=b+b+b+b := by omega
    simp only [mulFour,Int.mul_add]
    omega

def centeredProfile (n : Nat) : List Int := (raw n).map (fun x => 2*x-((n:Int)-1))

theorem centeredProfileSquares (n : Nat) :
  3*squareSum (centeredProfile n) = (n:Int)*((n:Int)*(n:Int)-1) := by
  unfold centeredProfile
  rw [centeredSquaresExpand]
  have h1 := rawSum n
  have h2 := rawSquares n
  have hl : (raw n).length = n := by simp [raw]
  rw [hl]
  -- weighted linear combination of the two known identities
  have h3 := congrArg (fun t : Int => ((n:Int)-1)*t) h1
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,sq] at *
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,mulTwo,twoMul,mulThree,threeMul,mulFourGlobal,mulSix,Int.mul_add,Int.add_mul] at *
  omega
#print axioms centeredProfileSquares
end ParityCenter
