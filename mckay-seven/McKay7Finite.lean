import Lean
namespace McKay7Finite

def pc (x : Nat) : Nat :=
  ((List.range 7).filter (fun i => x.testBit i)).length

def triples : List Nat := (List.range 128).filter (fun x => pc x == 3)
def edges : List Nat := (List.range 128).filter (fun x => pc x == 2)
def p (x y : Nat) : Int :=
  match pc (x &&& y) with
  | 0 => 3
  | 1 => -2
  | 2 => 3
  | _ => 18

def sqCheck : Bool := triples.all (fun x => triples.all (fun y =>
  (triples.map (fun z => p x z * p z y)).sum == 30 * p x y))

def incidCheck : Bool := triples.all (fun x => edges.all (fun e =>
  ((triples.filter (fun z => z &&& e == e)).map (p x)).sum ==
    (if x &&& e == e then 30 else 0)))

theorem dimensions : triples.length = 35 ∧ edges.length = 21 := by decide
theorem squareCheck : sqCheck = true := by native_decide
theorem incidenceCheck : incidCheck = true := by native_decide

/-- Exact integer witnesses for all enumerated triples x,y. -/
theorem squareIdentity (x y : Nat) (hx : x ∈ triples) (hy : y ∈ triples) :
    (triples.map (fun z => p x z * p z y)).sum = 30 * p x y := by
  have h := List.all_eq_true.mp squareCheck x hx
  have h2 := List.all_eq_true.mp h y hy
  exact beq_iff_eq.mp h2

theorem incidenceIdentity (x e : Nat) (hx : x ∈ triples) (he : e ∈ edges) :
    ((triples.filter (fun z => z &&& e == e)).map (p x)).sum =
      (if x &&& e == e then 30 else 0) := by
  have h := List.all_eq_true.mp incidenceCheck x hx
  have h2 := List.all_eq_true.mp h e he
  exact beq_iff_eq.mp h2

#print axioms dimensions
#print axioms squareIdentity
#print axioms incidenceIdentity
end McKay7Finite
