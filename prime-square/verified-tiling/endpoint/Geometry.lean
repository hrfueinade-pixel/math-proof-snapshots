import Endpoint
namespace Endpoint
def mid (k t : Nat) : List Nat := (List.replicate (t+1) [k+1,k]).flatten ++ [k+1]
def classes (k t : Nat) : List Nat := List.range k ++ mid k t ++ (List.range k).reverse

def sumClass (f : Nat → Int) (cs : List Nat) := (cs.map f).sum

theorem sumClass_append (f : Nat → Int) (a b : List Nat) :
    sumClass f (a++b)=sumClass f a + sumClass f b := by
  simp [sumClass, List.map_append, sum_append_int]

theorem replicate_sum (n : Nat) (z : Int) : (List.replicate n z).sum = (n:Int)*z := by
  induction n with
  | zero => simp
  | succ n ih =>
    change z + (List.replicate n z).sum = (↑(n+1):Int)*z
    rw [ih]
    simp [Int.natCast_add, Int.add_mul, Int.add_comm]
theorem mid_sum (k t : Nat) (f : Nat → Int) :
    sumClass f (mid k t) = (t+1:Int)*f k + (t+2:Int)*f (k+1) := by
  unfold mid
  rw [sumClass_append]
  change wt f (List.replicate (t+1) [k+1,k]).flatten + wt f [k+1] = _
  rw [wt_flatten,List.map_replicate,replicate_sum]
  simp [wt,Int.add_mul,Int.mul_add,Int.add_assoc,Int.mul_comm,Int.add_comm,Int.add_left_comm]
  omega
def countSum (c : Certificate) (t : Nat) (f : Nat → Int) : Int :=
  ((List.range c.size).map fun i => (c.count i).eval t * f i).sum
theorem classes3_sum (t : Nat) (f : Nat → Int) :
    sumClass f (classes 3 t) = countSum cert2 t f := by
  unfold classes countSum
  rw [sumClass_append,sumClass_append,mid_sum]
  change sumClass f [0,1,2] + ((↑t+1)*f 3 +(↑t+2)*f 4) + sumClass f [2,1,0] = _
  change _ = ([0,1,2,3,4].map fun i => (cert2.count i).eval t * f i).sum
  simp [sumClass,Certificate.count,cert2,Aff.eval,Int.add_mul,Int.mul_add]
  omega
theorem classes5_sum (t : Nat) (f : Nat → Int) :
    sumClass f (classes 5 t) = countSum cert3 t f := by
  unfold classes countSum
  rw [sumClass_append,sumClass_append,mid_sum]
  change sumClass f [0,1,2,3,4] + ((↑t+1)*f 5 +(↑t+2)*f 6) + sumClass f [4,3,2,1,0] = _
  change _ = ([0,1,2,3,4,5,6].map fun i => (cert3.count i).eval t * f i).sum
  simp [sumClass,Certificate.count,cert3,Aff.eval,Int.add_mul,Int.mul_add]
  omega
def longClass (d k h t : Nat) : List Nat :=
  (List.range k).drop h ++ mid k t ++ (List.range k).reverse.take (k-(d-h))
def shortClass (d k h : Nat) : List Nat :=
  (List.range k ++ [k+1]).drop h |>.take d
def longSum (c : Certificate) (h t : Nat) (f : Nat → Int) :=
  ((List.range c.size).map fun i => (c.long h i).eval t * f i).sum
def shortSum (c : Certificate) (h t : Nat) (f : Nat → Int) :=
  ((List.range c.size).map fun i => (c.short h i).eval t * f i).sum

theorem long2_sum (h t : Nat) (hh : h<3) (f : Nat → Int) :
    sumClass f (longClass 2 3 h t) = longSum cert2 h t f := by
  have H : h=0 ∨ h=1 ∨ h=2 := by omega
  rcases H with rfl|rfl|rfl <;>
    (unfold longClass longSum; rw [sumClass_append,sumClass_append,mid_sum];
     simp [List.range_succ,sumClass,Certificate.long,cert2,Aff.eval,Int.add_mul,Int.mul_add]; omega)
theorem long3_sum (h t : Nat) (hh : h<4) (f : Nat → Int) :
    sumClass f (longClass 3 5 h t) = longSum cert3 h t f := by
  have H : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases H with rfl|rfl|rfl|rfl <;>
    (unfold longClass longSum; rw [sumClass_append,sumClass_append,mid_sum];
     simp [List.range_succ,sumClass,Certificate.long,cert3,Aff.eval,Int.add_mul,Int.mul_add]; omega)

theorem short2_sum (h t : Nat) (hh : h<3) (f : Nat → Int) :
    sumClass f (shortClass 2 3 h) = shortSum cert2 h t f := by
  have H : h=0 ∨ h=1 ∨ h=2 := by omega
  rcases H with rfl|rfl|rfl <;>
    (simp [List.range_succ,shortClass,shortSum,sumClass,Certificate.short,cert2,Aff.eval] <;> omega)
theorem short3_sum (h t : Nat) (hh : h<4) (f : Nat → Int) :
    sumClass f (shortClass 3 5 h) = shortSum cert3 h t f := by
  have H : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases H with rfl|rfl|rfl|rfl <;>
    (simp [List.range_succ,shortClass,shortSum,sumClass,Certificate.short,cert3,Aff.eval] <;> omega)
theorem sum_map_flatMap (f : α → List Int) (xs : List α) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons,sum_append_int, ih]
theorem sum_map_mul (a : Int) (xs : List α) (f : α → Int) :
    a*(xs.map f).sum = (xs.map (fun x => a*f x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Int.mul_add,ih]
theorem board_class_eval (c : Certificate) (cs : List Nat) (t : Nat)
    (counts : ∀ f, sumClass f cs = countSum c t f) :
    sumClass (fun i => sumClass (fun j => (c.weight i j).eval t) cs) cs =
      c.board.eval t := by
  rw [counts]
  unfold countSum
  simp only [counts]
  rw [boardEval,sum_map_flatMap]
  unfold countSum
  congr 1
  apply List.map_congr_left
  intro i hi
  simpa [Int.mul_assoc] using (sum_map_mul ((c.count i).eval t) (List.range c.size) (fun j => (c.count j).eval t * (c.weight i j).eval t))
theorem place_class_eval (c : Certificate) (long short : List Nat) (h a b t : Nat)
    (hl : ∀ f, sumClass f long = longSum c h t f)
    (hs : ∀ f, sumClass f short = shortSum c h t f) :
    sumClass (fun i => (c.weight i a).eval t) long +
    sumClass (fun i => (c.weight i b).eval t) short = (c.place h a b).eval t := by
  rw [hl,hs,placeEval,sum_map_flatMap]
  unfold longSum shortSum
  induction List.range c.size with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.sum_nil] at *
    omega
theorem mid_succ (k t : Nat) : mid k (t+1) = [k+1,k] ++ mid k t := by
  simp [mid,List.replicate_succ,List.flatten_cons,List.append_assoc]
theorem mid_len (k t : Nat) : (mid k t).length = 2*t+3 := by
  induction t with
  | zero => simp [mid]
  | succ t ih => rw [mid_succ,List.length_append,ih]; simp; omega
theorem classes_len (k t : Nat) : (classes k t).length = 2*k+2*t+3 := by
  simp [classes,mid_len]; omega
theorem class_long_slice (d k h t : Nat) (hd : d≤k) (hh : h≤d) :
    ((classes k t).drop h).take (2*k+2*t+3-d) = longClass d k h t := by
  unfold classes longClass
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
  rw [← List.append_assoc]
  have heq : 2*k+2*t+3-d = ((List.range k).drop h ++ mid k t).length + (k-(d-h)) := by
    simp [mid_len];omega
  rw [heq,List.take_append]
theorem class_short_slice (d k h t : Nat) (hd : 2*d≤k+1) (hh : h≤d) :
    ((classes k t).drop h).take d = shortClass d k h := by
  have hk : h≤k := by omega
  unfold classes shortClass
  have hm : mid k t = [k+1] ++ ([k] ++ (List.replicate t [k+1,k]).flatten ++ [k+1]) := by
    simp [mid,List.replicate_succ,List.append_assoc]
  rw [hm]
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
  rw [← List.append_assoc]
  rw [List.drop_append_of_le_length (by simp; omega)]
  simp only [← List.append_assoc]
  repeat' rw [List.take_append_of_le_length (by simp [List.length_flatten]; omega)]

def adjOK (pairs : List (Nat×Nat)) : List Nat → Bool
  | a::b::xs => decide ((a,b)∈pairs) && adjOK pairs (b::xs)
  | _ => true
theorem adjOK2 (t : Nat) : adjOK cert2.pairs (classes 3 t) = true := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp only [classes,mid_succ,List.range_succ,List.range_zero,List.nil_append,
      List.reverse_cons,List.reverse_nil,List.append_assoc,List.cons_append] at ih ⊢
    simp [mid,List.replicate_succ,List.append_assoc,adjOK,cert2] at ih ⊢
    exact ih
theorem adjOK3 (t : Nat) : adjOK cert3.pairs (classes 5 t) = true := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp only [classes,mid_succ,List.range_succ,List.range_zero,List.nil_append,
      List.reverse_cons,List.reverse_nil,List.append_assoc,List.cons_append] at ih ⊢
    simp [mid,List.replicate_succ,List.append_assoc,adjOK,cert3] at ih ⊢
    exact ih
theorem mid_succ_right (k t : Nat) : mid k (t+1) = mid k t ++ [k,k+1] := by
  induction t with
  | zero => simp [mid]
  | succ t ih =>
    rw [mid_succ k (t+1),ih,← List.append_assoc,← mid_succ,ih]
theorem mid_palindrome (k t : Nat) : (mid k t).reverse=mid k t := by
  induction t with
  | zero => simp [mid]
  | succ t ih =>
    rw [mid_succ,List.reverse_append,ih]
    change mid k t ++ [k,k+1] = [k+1,k] ++ mid k t
    rw [← mid_succ_right,mid_succ]
theorem classes_palindrome (k t : Nat) : (classes k t).reverse = classes k t := by
  simp [classes,List.reverse_append,mid_palindrome,List.append_assoc]
theorem adj_at (pairs : List (Nat×Nat)) (xs : List Nat) (ok : adjOK pairs xs=true)
    (j a b : Nat) (ha : xs[j]?=some a) (hb : xs[j+1]?=some b) : (a,b)∈pairs := by
  induction xs generalizing j a b with
  | nil => simp at ha
  | cons x xs ih =>
    cases xs with
    | nil => simp at hb
    | cons y ys =>
      simp [adjOK] at ok
      cases j with
      | zero =>
        simp at ha hb
        subst a;subst b
        exact ok.1
      | succ j =>
        exact ih ok.2 j a b (by simpa using ha) (by simpa [Nat.add_assoc] using hb)
def classAt (cs : List Nat) (x : Nat) := (cs[x]?).getD 0
theorem classAt_range (cs : List Nat) :
    (List.range cs.length).map (classAt cs) = cs := by
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp [classAt,List.getElem_map,List.getElem_range,List.getElem?_eq_getElem h2]
theorem classAt_slice (cs : List Nat) (h len : Nat) (bound : h+len≤cs.length) :
    (List.range' h len).map (classAt cs) = (cs.drop h).take len := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<len
  · have hx : h+i<cs.length := by omega
    simp [List.getElem?_map,List.getElem?_range' hi,List.getElem?_take,hi,List.getElem?_drop,
      Nat.one_mul,classAt,List.getElem?_eq_getElem hx]
  · have hn : (List.range' h len)[i]? = none := by
      apply List.getElem?_eq_none_iff.mpr
      simpa using Nat.le_of_not_lt hi
    simp [List.getElem?_map,hn,List.getElem?_take,hi]
theorem classAt_reflect (cs : List Nat) (pal : cs.reverse=cs) (x : Nat) (hx : x<cs.length) :
    classAt cs (cs.length-1-x) = classAt cs x := by
  unfold classAt
  have h := List.getElem?_reverse (l:=cs) hx
  rw [pal] at h
  rw [←h]
end Endpoint
#print axioms Endpoint.classAt_range
#print axioms Endpoint.classAt_slice
#print axioms Endpoint.classAt_reflect
