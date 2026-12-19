import Lean
namespace Sum14

def weights : List (Nat × Int) := [(16263,17052), (16093,61178), (16077,37729), (16015,18865), (15931,9982), (15887,83849), (15710,29583), (15603,56497), (15391,21149), (15261,10038), (15198,15036), (15091,44800), (15062,10667), (15018,7343), (14841,46021), (14781,48728), (14749,55124), (14623,1765), (14367,28667), (14190,16265), (14006,24608), (13933,61403), (13814,24021), (13750,43096), (13690,50633), (13309,27284), (13293,20679), (13291,29398), (13283,5379), (13241,56281), (13165,38300), (13117,50292), (12791,52456), (12535,15271), (12231,6223), (12199,97706), (12089,25075), (11997,31021), (11946,69137), (11835,32429), (11766,13390), (11742,15488), (11702,90658), (11614,76184), (11235,11383), (11222,30013), (11178,35882), (10986,4177), (10974,8126), (10942,24686), (10923,22924), (10591,62943), (10211,10968), (10171,38157), (10105,14384), (10045,17099), (10043,4757), (10041,47283), (9965,9929), (9853,11399), (9655,17369), (9187,51773), (8150,7340), (8141,17168), (8135,24594), (8045,4829), (7803,37086), (7801,18474), (7673,18005), (7646,16495), (7546,8467), (7417,16617), (7389,2355), (7149,9833), (7133,10397), (7126,41549), (7038,4866), (7022,24982), (7021,44091), (6902,10524), (6878,5033), (6871,17179), (6870,102097), (6621,22947), (6142,28636), (6122,20393), (6115,10110), (6010,32095), (5998,28882), (5878,22942), (5499,12244), (5498,56705), (4067,18909), (4045,21910), (4039,20527), (3833,26223), (3805,13360), (3705,24114), (3549,10949), (3325,39576), (3293,29908), (3047,52588), (3031,3491), (2527,4327), (2271,7675), (2019,25895), (999,18926), (127,4689)]


def hasBit (s i : Nat) : Bool := s.testBit (i-1)

def validShift (d : Nat) : Bool :=
  (List.range 14).all fun i =>
    (List.range 14).all fun j =>
      let a := i + 1
      let b := j + 1
      decide (a+b > 14) || hasBit d a || hasBit d b || hasBit d (a+b)

def parity (s : Nat) : Bool :=
  (List.range 14).foldl (fun acc i => xor acc (s.testBit i)) false

def eigenvalue (s : Nat) : Int :=
  weights.foldl (fun total (d,w) => total + if parity (s &&& d) then -w else w) 0

theorem admissible : weights.all (fun (d,w) => decide (d < 16384 ∧ 0 < w) && validShift d) = true := by
  native_decide

theorem constantMass : eigenvalue 0 = 3000004 := by native_decide

theorem spectralFloor : (List.range 16384).all (fun s => decide (-1000008 ≤ eigenvalue s)) = true := by
  native_decide

theorem attainingRow : eigenvalue 2186 = -1000008 := by native_decide

theorem floor4096 : (16384 * 1000008 : Nat) / (3000004 + 1000008) = 4096 := by decide

theorem arithmeticBound (m : Int)
    (h : (3000004 + 1000008) * m ≤ 16384 * 1000008) : m ≤ 4096 := by
  omega

#print axioms admissible
#print axioms constantMass
#print axioms spectralFloor
#print axioms attainingRow
#print axioms floor4096
#print axioms arithmeticBound
def ContainsSum (x y : Nat) : Prop :=
  ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ a+b ≤ 14 ∧
  hasBit x a = true ∧ hasBit x b = true ∧ hasBit x (a+b) = true ∧
  hasBit y a = true ∧ hasBit y b = true ∧ hasBit y (a+b) = true

theorem validShiftNoIntersection {d x y : Nat} (h : validShift d = true)
    (hxy : x ^^^ y = d) : ¬ ContainsSum x y := by
  rintro ⟨a,b,ha,hb,hab,xa,xb,xab,ya,yb,yab⟩
  have vanish (i : Nat) (hx : hasBit x i = true) (hy : hasBit y i = true) :
      hasBit d i = false := by
    rw [← hxy, hasBit, Nat.testBit_xor]
    unfold hasBit at hx hy
    simp [hx,hy]
  have e := (List.all_eq_true.mp h) (a-1) (List.mem_range.mpr (by omega))
  have f := (List.all_eq_true.mp e) (b-1) (List.mem_range.mpr (by omega))
  have ea : a-1+1=a := by omega
  have eb : b-1+1=b := by omega
  simp only [ea, eb, vanish a xa ya, vanish b xb yb, vanish (a+b) xab yab] at f
  simp [show ¬ a+b>14 by omega] at f

theorem squaredBoundImplies (m : Int) (hm : 0 ≤ m)
    (h : 0 ≤ m * (16384 * 1000008 - (3000004 + 1000008) * m)) :
    m ≤ 4096 := by
  by_cases hh : m = 0
  · omega
  have hp : 0 < m := by omega
  have hh' : m * 0 ≤ m * (16384 * 1000008 - (3000004 + 1000008) * m) := by
    simpa using h
  have hr := Int.le_of_mul_le_mul_left hh' hp
  exact arithmeticBound m (by omega)

#print axioms validShiftNoIntersection
#print axioms squaredBoundImplies

theorem tailSpectrum (K : Int) (xs : List (Int × Int))
    (h : ∀ p ∈ xs, -K ≤ p.1 ∧ 0 ≤ p.2) :
    0 ≤ (xs.map (fun p => p.1 * p.2)).sum +
      K * (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have hh := ih (fun x hx => h x (by simp [hx]))
    have hm := Int.mul_nonneg (show 0 ≤ p.1 + K by omega) hp.2
    simp only [Int.add_mul] at hm
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    omega

-- The two hypotheses are precisely unnormalized Parseval and the vanishing
-- weighted energy, with the contribution at the zero character separated.
theorem hoffmanFromIdentities (m : Int) (hm : 0 ≤ m)
    (nonzeroCoeffs : List (Int × Int))
    (floorAndSquares : ∀ p ∈ nonzeroCoeffs, -1000008 ≤ p.1 ∧ 0 ≤ p.2)
    (parseval : m*m + (nonzeroCoeffs.map Prod.snd).sum = 16384*m)
    (energy : 3000004*(m*m) +
      (nonzeroCoeffs.map (fun p => p.1*p.2)).sum = 0) : m ≤ 4096 := by
  have hh := tailSpectrum 1000008 nonzeroCoeffs floorAndSquares
  have hsq : 0 ≤ m * (16384 * 1000008 - (3000004 + 1000008) * m) := by
    simp only [Int.mul_sub, Int.add_mul, Int.mul_add]
    rw [Int.mul_comm m (16384 * 1000008), Int.mul_comm m (3000004*m),
      Int.mul_comm m (1000008*m)]
    simp only [Int.mul_assoc]
    omega
  exact squaredBoundImplies m hm hsq

#print axioms hoffmanFromIdentities

end Sum14

namespace RecursiveWalsh
def cube : Nat → Type
| 0 => Unit
| n+1 => Bool × cube n

def cubeSum : (n : Nat) → (cube n → Int) → Int
| 0, f => f ()
| n+1, f => cubeSum n (fun x => f (false,x)) + cubeSum n (fun x => f (true,x))

def walsh : (n : Nat) → (cube n → Int) → cube n → Int
| 0, f, _ => f ()
| n+1, f, (b,s) =>
  let a := walsh n (fun x => f (false,x)) s
  let c := walsh n (fun x => f (true,x)) s
  if b then a-c else a+c

theorem sum_add (n : Nat) (f g : cube n → Int) :
    cubeSum n (fun x => f x+g x) = cubeSum n f + cubeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum]
    rw [ih, ih]
    omega

theorem sum_scale (n : Nat) (k : Int) (f : cube n → Int) :
    cubeSum n (fun x => k*f x) = k*cubeSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum]
    rw [ih,ih,Int.mul_add]

theorem squarePair (a b c d : Int) :
    (a+b)*(c+d)+(a-b)*(c-d) = 2*(a*c+b*d) := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.add_assoc]
  omega

theorem parseval (n : Nat) (f g : cube n → Int) :
    cubeSum n (fun s => walsh n f s * walsh n g s) =
      (2 : Int)^n * cubeSum n (fun x => f x*g x) := by
  induction n with
  | zero => simp [cubeSum, walsh]
  | succ n ih =>
    rw [cubeSum, ← sum_add]
    simp only [walsh, Bool.false_eq_true, ↓reduceIte]
    simp only [squarePair, sum_scale, sum_add, ih]
    rw [cubeSum, Int.pow_succ, Int.mul_assoc, Int.mul_left_comm,
      Int.mul_add, Int.mul_add]
    omega

#print axioms parseval
def cubeXor : (n : Nat) → cube n → cube n → cube n
| 0, _, _ => ()
| n+1, (a,x), (b,y) => (xor a b, cubeXor n x y)

def character : (n : Nat) → cube n → cube n → Int
| 0, _, _ => 1
| n+1, (a,x), (b,y) =>
  if a && b then -(character n x y) else character n x y

theorem translation (n : Nat) (f : cube n → Int) (s d : cube n) :
    walsh n (fun x => f (cubeXor n x d)) s =
    character n s d * walsh n f s := by
  induction n with
  | zero =>
    cases s; cases d
    simp [walsh,character,cubeXor]
  | succ n ih =>
    obtain ⟨a,s⟩ := s
    obtain ⟨b,d⟩ := d
    have h0 := ih (fun x => f (false,x)) s d
    have h1 := ih (fun x => f (true,x)) s d
    cases a <;> cases b <;>
      simp [walsh, cubeXor, character, h0, h1, Int.mul_add, Int.mul_sub,
        Int.neg_mul] <;> omega

theorem energyIdentity (n : Nat) (f : cube n → Int) (d : cube n) :
    cubeSum n (fun s => character n s d * (walsh n f s * walsh n f s)) =
      (2 : Int)^n * cubeSum n (fun x => f x * f (cubeXor n x d)) := by
  have h := parseval n f (fun x => f (cubeXor n x d))
  simp only [translation] at h
  have h' (s : cube n) : walsh n f s * (character n s d * walsh n f s) =
      character n s d * (walsh n f s * walsh n f s) := Int.mul_left_comm _ _ _
  simp only [h'] at h
  exact h

#print axioms translation
#print axioms energyIdentity
def spectrum (n : Nat) (ws : List (cube n × Int)) (s : cube n) : Int :=
  (ws.map (fun (d,w) => w * character n s d)).sum

def correlate (n : Nat) (ws : List (cube n × Int)) (f : cube n → Int) (x : cube n) : Int :=
  (ws.map (fun (d,w) => w * (f x * f (cubeXor n x d)))).sum

theorem weightedEnergy (n : Nat) (ws : List (cube n × Int)) (f : cube n → Int) :
    cubeSum n (fun s => spectrum n ws s * (walsh n f s * walsh n f s)) =
      (2 : Int)^n * cubeSum n (correlate n ws f) := by
  induction ws with
  | nil =>
    have h0 : cubeSum n (fun (_ : cube n) => (0 : Int)) = 0 := by
      simpa using sum_scale n 0 (fun _ => 0)
    change cubeSum n (fun s => 0 * (walsh n f s * walsh n f s)) =
      (2:Int)^n * cubeSum n (fun _ => 0)
    simp [h0]
  | cons p ws ih =>
    obtain ⟨d,w⟩ := p
    simp only [spectrum, correlate, List.map_cons, List.sum_cons, Int.add_mul, Int.mul_assoc]
    change _ = (2:Int)^n * cubeSum n (fun x =>
      w * (f x * f (cubeXor n x d)) + correlate n ws f x)
    rw [sum_add, sum_add, sum_scale, sum_scale]
    rw [energyIdentity n f d]
    change _ + cubeSum n (fun s => spectrum n ws s * (walsh n f s * walsh n f s)) =
      _ * (_ + cubeSum n (correlate n ws f))
    rw [ih, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm w ((2:Int)^n)]

#print axioms weightedEnergy
end RecursiveWalsh
open Sum14 RecursiveWalsh
namespace Actual14
def atBit : (n : Nat) → cube n → Nat → Bool
| 0, _, _ => false
| _+1, (b,_), 0 => b
| n+1, (_,x), i+1 => atBit n x i

theorem atBitXor (n : Nat) (x d : cube n) (i : Nat) :
    atBit n (cubeXor n x d) i = xor (atBit n x i) (atBit n d i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases x; cases d
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ i

def decode (n s : Nat) : cube n :=
  match n with
  | 0 => ()
  | n+1 => (s.testBit 0, decode n (s/2))

def shifts := weights.map fun (d,w) => (decode 14 d,w)

def hasAt (d : cube 14) (a : Nat) := atBit 14 d (a-1)

def valid (d : cube 14) : Bool :=
  (List.range 14).all fun i => (List.range 14).all fun j =>
    let a := i+1
    let b := j+1
    decide (a+b > 14) || hasAt d a || hasAt d b || hasAt d (a+b)

theorem allShiftValid : shifts.all (fun p => valid p.1) = true := by native_decide

def intersects (x y : cube 14) : Prop :=
  ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ a+b ≤ 14 ∧
  hasAt x a = true ∧ hasAt x b = true ∧ hasAt x (a+b) = true ∧
  hasAt y a = true ∧ hasAt y b = true ∧ hasAt y (a+b) = true

theorem shiftNoSum (x d : cube 14) (hv : valid d = true) :
    ¬ intersects x (cubeXor 14 x d) := by
  rintro ⟨a,b,ha,hb,hab,xa,xb,xab,ya,yb,yab⟩
  have no (i : Nat) (hx : hasAt x i = true) (hy : hasAt (cubeXor 14 x d) i = true) :
      hasAt d i = false := by
    unfold hasAt at hx hy ⊢
    rw [atBitXor, hx] at hy
    cases h : atBit 14 d (i-1)
    · rfl
    · simp [h] at hy
  have e := (List.all_eq_true.mp hv) (a-1) (List.mem_range.mpr (by omega))
  have e' := (List.all_eq_true.mp e) (b-1) (List.mem_range.mpr (by omega))
  have ea : a-1+1=a := by omega
  have eb : b-1+1=b := by omega
  simp only [ea, eb, no a xa ya, no b xb yb, no (a+b) xab yab] at e'
  simp [show ¬ a+b>14 by omega] at e'

def familyMass (f : cube 14 → Bool) : Int := cubeSum 14 (fun x => if f x then 1 else 0)

def sumIntersecting (f : cube 14 → Bool) : Prop :=
  ∀ x y, f x = true → f y = true → intersects x y

theorem localCorrelationZero (f : cube 14 → Bool) (h : sumIntersecting f)
    (x d : cube 14) (hd : valid d = true) :
    (if f x then (1:Int) else 0) * (if f (cubeXor 14 x d) then 1 else 0) = 0 := by
  cases hx : f x
  · simp [hx]
  · cases hy : f (cubeXor 14 x d)
    · simp [hy]
    · exact False.elim (shiftNoSum x d hd (h x _ hx hy))

#print axioms allShiftValid
#print axioms localCorrelationZero
def enum : (n : Nat) → List (cube n)
| 0 => [()]
| n+1 => (enum n).map (false,·) ++ (enum n).map (true,·)

def zero : (n : Nat) → cube n
| 0 => ()
| n+1 => (false, zero n)

theorem enumHead (n : Nat) : enum n = zero n :: (enum n).tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∃ t, enum n = zero n :: t := ⟨_, ih⟩
    obtain ⟨t,ht⟩ := h
    simp [enum, zero, ht]

theorem sumAppend (l r : List Int) : (l++r).sum = l.sum+r.sum := by
  induction l with
  | nil => simp
  | cons p ps ih => simp [ih]; omega

theorem sumNonneg (l : List Int) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    have h₁ := h p (by simp)
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons]; omega

theorem sumEqZero (l : List Int) (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.sum_cons, h p (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem sqNonneg (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem cubeSumEnum (n : Nat) (f : cube n → Int) :
    cubeSum n f = ((enum n).map f).sum := by
  induction n with
  | zero => simp [enum, cubeSum]
  | succ n ih =>
    simp [enum,cubeSum,List.map_map,sumAppend, ih,Function.comp_def]

theorem walshZero (n : Nat) (f : cube n → Int) :
    walsh n f (zero n) = cubeSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [walsh,zero,cubeSum,ih]

theorem cubeFloor : (enum 14).all (fun s => decide (-1000008 ≤ spectrum 14 shifts s)) = true := by
  native_decide

theorem cubeMass : spectrum 14 shifts (zero 14) = 3000004 := by native_decide

theorem familyBound (f : cube 14 → Bool) (h : sumIntersecting f) :
    familyMass f ≤ 4096 := by
  let ind : cube 14 → Int := fun x => if f x then 1 else 0
  let m := familyMass f
  have hm : 0 ≤ m := by
    change 0 ≤ cubeSum 14 ind
    rw [cubeSumEnum]
    exact sumNonneg _ (fun x hx => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      simp [ind]; split <;> omega)
  let t := (enum 14).tail
  let scores := t.map fun s => (spectrum 14 shifts s, walsh 14 ind s * walsh 14 ind s)
  have ht : enum 14 = zero 14 :: t := enumHead 14
  have hz : walsh 14 ind (zero 14) = m := walshZero 14 ind
  have he0 := weightedEnergy 14 shifts ind
  have hcorr : correlate 14 shifts ind = fun _ => 0 := by
    funext x
    have hs (q : cube 14 × Int) (hq : q ∈ shifts) :
        q.2 * (ind x * ind (cubeXor 14 x q.1)) = 0 := by
      have hv := List.all_eq_true.mp allShiftValid q hq
      rw [show ind x * ind (cubeXor 14 x q.1) = 0 from localCorrelationZero f h x q.1 hv, Int.mul_zero]
    unfold correlate
    apply sumEqZero
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact hs p hp
  rw [hcorr] at he0
  have hzero : cubeSum 14 (fun _ => 0) = 0 := by native_decide
  rw [hzero, Int.mul_zero, cubeSumEnum, ht] at he0
  simp only [List.map_cons, List.sum_cons, cubeMass, hz] at he0
  have hp := parseval 14 ind ind
  have hsqr : (fun x => ind x * ind x) = ind := by
    funext x
    simp [ind]; split <;> decide
  rw [hsqr] at hp
  rw [cubeSumEnum, ht] at hp
  simp only [List.map_cons, List.sum_cons,hz] at hp
  change m*m + _ = (2:Int)^14 * m at hp
  apply hoffmanFromIdentities m hm scores
  · intro p hh
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hh
    exact ⟨of_decide_eq_true (List.all_eq_true.mp cubeFloor s (by rw [ht]; exact List.mem_cons_of_mem _ hs)), sqNonneg _⟩
  · simpa [scores,List.map_map,Function.comp_def] using hp
  · simpa [scores,List.map_map,Function.comp_def] using he0

#print axioms familyBound
def extremal (x : cube 14) : Bool := hasAt x 1 && hasAt x 2

theorem extremalValid : sumIntersecting extremal := by
  intro x y hx hy
  have ⟨x1,x2⟩ := Bool.and_eq_true_iff.mp hx
  have ⟨y1,y2⟩ := Bool.and_eq_true_iff.mp hy
  exact ⟨1,1,by decide,by decide,by decide,x1,x1,x2,y1,y1,y2⟩

theorem extremalMass : familyMass extremal = 4096 := by native_decide

theorem exactMaximum :
    (∀ f, sumIntersecting f → familyMass f ≤ 4096) ∧
    (∃ f, sumIntersecting f ∧ familyMass f = 4096) :=
  ⟨familyBound, ⟨extremal,extremalValid,extremalMass⟩⟩

#print axioms exactMaximum
end Actual14
