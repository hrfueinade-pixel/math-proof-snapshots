import Winning
#print axioms QGT.check_sound
#print axioms QGT.verified432
#print axioms QGT.identifies432
#print axioms QGT.lower432
example : ∃ tree : QGT.Tree, ∀ i j : Nat, i < 9 → j < 432 →
    QGT.run 9 i j 9 tree = some (i,j) := QGT.lower432
