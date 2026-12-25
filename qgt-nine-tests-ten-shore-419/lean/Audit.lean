import Winning
namespace QGT
example : ∃ tree : Tree, ∀ i j : Nat, i < 10 → j < 419 →
    run 10 i j 9 tree = some (i,j) := lower419
#print axioms check_sound
#print axioms verified419
#print axioms identifies419
#print axioms lower419
end QGT
