import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace McKay7Arithmetic

def P (t : ℝ) : ℝ := 656*t^4-512*t^3+192*t^2-32*t+11
def Q (t : ℝ) : ℝ := 48*t^2-16*t+3
def cubic (t : ℝ) : ℝ := 56*t^3+19*t^2+19*t-4

theorem symmetry_core (a b lam : ℝ) (ha : |a| ≤ 349/1000)
    (hb : |b| ≤ 349/1000) (hl : 148/405 ≤ lam) :
    a^2+a*b+b^2 < lam := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have haa : a^2 ≤ (349/1000:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ a+349/1000 by linarith [ha'.1])
                          (show 0 ≤ 349/1000-a by linarith [ha'.2])]
  have hbb : b^2 ≤ (349/1000:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ b+349/1000 by linarith [hb'.1])
                          (show 0 ≤ 349/1000-b by linarith [hb'.2])]
  nlinarith [sq_nonneg (a-b)]

theorem witness : P (1/6) / (9 * Q (1/6)^2) = 148/405 := by norm_num [P,Q]

theorem derivativeIdentity (t : ℝ) :
    (2624*t^3-1536*t^2+384*t-32)*Q t
      - 2*P t*(96*t-16) = 64*(t-1)*cubic t := by
  unfold P Q cubic
  ring

theorem denomPositive (t : ℝ) : 0 < Q t := by
  unfold Q
  nlinarith [sq_nonneg (t-1/6)]

theorem cubicDerivativePositive (t : ℝ) : 0 < 168*t^2+38*t+19 := by
  nlinarith [sq_nonneg (t+19/168)]

theorem dominant_gt_54 (x lam : ℝ)
    (hl : 148/405 ≤ lam) (hmax : lam ≤ x)
    (hbound : lam ≤ x^2+(7/10-x)*(1-x)) : 27/50 < x := by
  by_contra h
  have hhi : x ≤ 27/50 := le_of_not_gt h
  have hlo : 73/200 ≤ x := by linarith
  have hprod := mul_nonneg (show 0 ≤ x-73/200 by linarith)
    (show 0 ≤ 27/50-x by linarith)
  nlinarith

theorem dominant_gt_55 (x lam : ℝ)
    (hl : 148/405 ≤ lam) (hx : 27/50 ≤ x)
    (h : lam ≤ x^2+(1-x)*(369/1000)^2) : 11/20 < x := by
  by_contra hh
  have hhi : x ≤ 11/20 := le_of_not_gt hh
  have hsq : x^2 ≤ (11/20:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 11/20-x by linarith)
                         (show 0 ≤ 11/20+x by linarith)]
  nlinarith

#print axioms dominant_gt_54
#print axioms dominant_gt_55
#print axioms symmetry_core
#print axioms witness
#print axioms derivativeIdentity
#print axioms denomPositive
#print axioms cubicDerivativePositive
end McKay7Arithmetic
