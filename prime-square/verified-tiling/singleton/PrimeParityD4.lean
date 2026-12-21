import PrimeParityBounds
namespace ParityCenter
abbrev IPoint := Int × Int
inductive Form where
  | X | Y | U | V
deriving DecidableEq, Repr

def Form.eval : Form → IPoint → Int
  | .X, z => z.1
  | .Y, z => z.2
  | .U, z => z.1+z.2
  | .V, z => z.1-z.2

/-- D4 signed coordinate permutations with arbitrary integral translation. -/
structure Placement where
  swap : Bool
  negX : Bool
  negY : Bool
  tx : Int
  ty : Int

def signed (b : Bool) (v : Int) : Int := if b then -v else v
def Placement.act (g : Placement) (z : IPoint) : IPoint :=
  let x := if g.swap then z.2 else z.1
  let y := if g.swap then z.1 else z.2
  (signed g.negX x + g.tx, signed g.negY y + g.ty)

/-- Every form is carried to a signed form plus a constant. -/
theorem Placement.form_transport (g : Placement) (f : Form) :
    ∃ (f' : Form) (neg : Bool) (offset : Int), ∀ z : IPoint, f.eval (g.act z) = signed neg (f'.eval z) + offset := by
  rcases g with ⟨s,nx,ny,tx,ty⟩
  cases f <;> cases s <;> cases nx <;> cases ny <;>
    first
    | exact ⟨.X,false,tx,by intro z; rfl⟩
    | exact ⟨.X,true,tx,by intro z; rfl⟩
    | exact ⟨.Y,false,tx,by intro z; rfl⟩
    | exact ⟨.Y,true,tx,by intro z; rfl⟩
    | exact ⟨.X,false,ty,by intro z; rfl⟩
    | exact ⟨.X,true,ty,by intro z; rfl⟩
    | exact ⟨.Y,false,ty,by intro z; rfl⟩
    | exact ⟨.Y,true,ty,by intro z; rfl⟩
    | exact ⟨.U,false,tx+ty,by intro z; simp [Form.eval,Placement.act,signed]; omega⟩
    | exact ⟨.U,true,tx+ty,by intro z; simp [Form.eval,Placement.act,signed]; omega⟩
    | exact ⟨.V,false,tx+ty,by intro z; simp [Form.eval,Placement.act,signed]; omega⟩
    | exact ⟨.V,true,tx+ty,by intro z; simp [Form.eval,Placement.act,signed]; omega⟩
    | exact ⟨.U,false,tx-ty,by intro z; simp [Form.eval,Placement.act,signed]; omega⟩
    | exact ⟨.U,true,tx-ty,by intro z; simp [Form.eval,Placement.act,signed]; omega⟩
    | exact ⟨.V,false,tx-ty,by intro z; simp [Form.eval,Placement.act,signed]; omega⟩
    | exact ⟨.V,true,tx-ty,by intro z; simp [Form.eval,Placement.act,signed]; omega⟩

def line (f : Form) (k : Int) (z : IPoint) : Bool := decide (f.eval z = k)

def Aligned (cells : List IPoint) (c : IPoint) : Prop :=
  ∀ f k, hits (line f k) cells % 2 = if line f k c then 1 else 0

theorem aligned_transport (cells : List IPoint) (c : IPoint) (g : Placement)
    (hal : Aligned cells c) : Aligned (cells.map g.act) (g.act c) := by
  intro f k
  obtain ⟨f',neg,offset,h⟩ := g.form_transport f
  let k' := signed neg (k-offset)
  have eq (z : IPoint) : line f k (g.act z) = line f' k' z := by
    simp only [line,h]
    cases neg <;> simp [signed,k'] <;> omega
  rw [hits_map]
  have eqf : (fun a => line f k (g.act a)) = line f' k' := funext eq
  rw [eqf,eq c]
  exact hal f' k'

#print axioms Placement.form_transport
#print axioms aligned_transport
end ParityCenter
