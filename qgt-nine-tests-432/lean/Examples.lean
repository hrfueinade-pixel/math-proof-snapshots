import Checker
namespace QGT
-- A row-only pool then a column-only pool on two groups of size two.
def tiny : Tree := .ask 2
  (.ask 8 (.stop 0 0) (.stop 0 1) (.stop 0 0))
  (.ask 8 (.stop 1 0) (.stop 1 1) (.stop 0 0))
  (.stop 0 0)

example : Identifies 2 2 2 tiny := check_sound (by decide +kernel)
example : check 2 2 1 tiny = false := by decide +kernel
example : check 2 2 2 (.stop 0 0) = false := by decide +kernel
example : run 2 1 1 0 (.stop 1 1) = some (1,1) := rfl
example : answer 10 2 1 1 = 2 := rfl
end QGT
