import QGTActiveTransport

namespace QGTUpper.ActiveExample

inductive Raw where
  | zeroH | first | zeroW | second | third

inductive Canon where
  | a | b | c

def h : Raw → Nat
  | .zeroH => 0
  | .first => 3
  | .zeroW => 6
  | .second => 1
  | .third => 2

def w : Raw → Nat
  | .zeroH => 7
  | .first => 2
  | .zeroW => 0
  | .second => 4
  | .third => 3

def H : Canon → Nat
  | .a => 1
  | _ => 2

def W : Canon → Nat
  | .a => 4
  | _ => 3

def img : Raw → Canon
  | .first => .c
  | .third => .b
  | _ => .a

def pre : Canon → Raw
  | .a => .second
  | .b => .third
  | .c => .first

def sw : Raw → Bool
  | .first => true
  | _ => false

def forward : RectEmbedding h w H W where
  site i := ⟨img i.1, by rcases i with ⟨i,p⟩; cases i <;> decide +revert⟩
  inject := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ e
    have he : img i = img j := congrArg (fun z => z.1) e
    apply Subtype.ext
    cases i <;> cases j <;> simp_all [h,w,img, Nat.lt_irrefl] <;> (dsimp [h,w] at *; omega)
  flip i := sw i.1
  left_eq := by rintro ⟨i,p⟩; cases i <;> simp_all [h,w,H,img,sw,Nat.lt_irrefl] <;> (dsimp [h,w] at *; omega)
  right_eq := by rintro ⟨i,p⟩; cases i <;> simp_all [h,w,W,img,sw,Nat.lt_irrefl] <;> (dsimp [h,w] at *; omega)

def backward : RectEmbedding H W h w where
  site i := ⟨pre i.1, by rcases i with ⟨i,p⟩; cases i <;> decide +revert⟩
  inject := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ e
    have he : pre i = pre j := congrArg (fun z => z.1) e
    apply Subtype.ext
    cases i <;> cases j <;> simp_all [pre]
  flip i := sw (pre i.1)
  left_eq := by rintro ⟨i,p⟩; cases i <;> rfl
  right_eq := by rintro ⟨i,p⟩; cases i <;> rfl

/-- From (0,7),(3,2),(6,0),(1,4),(2,3) to (1,4),(2,3),(2,3).
The two identical surviving shapes are distinct occurrences. The (3,2)
component is flipped and becomes the last (2,3) occurrence. -/
theorem mixedExample (d : Nat) : rectStrategy h w d ↔ rectStrategy H W d :=
  rectStrategy_congr_active forward backward d

#print axioms mixedExample

end QGTUpper.ActiveExample
