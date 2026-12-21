import Lean
namespace PrimeSquare

theorem alignedCounts (p a b : Int) (hp : 0 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = p)
    (ho : p % 2 = 1) (hdiv : p ∣ b-a) : a = 0 ∨ b = 0 := by
  obtain ⟨k, hk⟩ := hdiv
  have hu : k ≤ 1 := by
    by_cases h : k ≤ 1
    · exact h
    · have h0 : 0 ≤ k - 2 := by omega
      have hm := Int.mul_nonneg (show 0 ≤ p by omega) h0
      rw [Int.mul_sub, show p * 2 = p + p by omega] at hm
      omega
  have hl : -1 ≤ k := by
    by_cases h : -1 ≤ k
    · exact h
    · have h0 : 0 ≤ -2 - k := by omega
      have hm := Int.mul_nonneg (show 0 ≤ p by omega) h0
      rw [Int.mul_sub, show p * (-2) = -p - p by omega] at hm
      omega
  have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hcases with h | h | h
  · rw [h, show p * (-1) = -p by omega] at hk
    exact Or.inr (by omega)
  · rw [h, Int.mul_zero] at hk
    omega
  · rw [h, Int.mul_one] at hk
    exact Or.inl (by omega)

theorem axisAlignment {R : Type} [Add R] [Sub R] [Mul R]
    (F H Ux Uy Vx Vy B : R) (eval : R → Int)
    (p a b : Int) (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=p) (ho : p % 2 = 1)
    (hx : F*Ux + H*Vx = B) (hy : H*Uy + F*Vy = B)
    (rearrange : F*Ux + H*Vx = H*Uy + F*Vy →
      H*(Vx-Uy) = F*(Vy-Ux))
    (cancelCoprime : ∀ x y : R, H*x = F*y → ∃ z : R, x = F*z)
    (evalMul : ∀ x y : R, eval (x*y) = eval x * eval y)
    (evalSub : ∀ x y : R, eval (x-y) = eval x - eval y)
    (hF : eval F = p) (hV : eval Vx = b) (hU : eval Uy = a) :
    a=0 ∨ b=0 := by
  obtain ⟨z, hz⟩ := cancelCoprime _ _ (rearrange (hx.trans hy.symm))
  have hev := congrArg eval hz
  rw [evalSub, evalMul, hF, hV, hU] at hev
  exact alignedCounts p a b hp ha hb hs ho ⟨eval z, hev⟩
#print axioms alignedCounts
#print axioms axisAlignment
end PrimeSquare

namespace PrimeSquareOrient
def sgn (flip : Bool) (x : Int) : Int :=
  if flip then -x else x

def profile (T : Int → Int → Prop) (sw sx sy : Bool) (x y : Int) : Prop :=
  if sw then T (sgn sx y) (sgn sy x)
  else T (sgn sx x) (sgn sy y)

theorem twoTypes (T : Int → Int → Prop)
    (h : ∀ x y, T (-x) (-y) ↔ T x y)
    (sw sx sy : Bool) :
    ∃ z : Bool, ∀ x y, profile T sw sx sy x y ↔ profile T sw false z x y := by
  cases sx
  · exact ⟨sy, fun x y => Iff.rfl⟩
  · refine ⟨!sy, ?_⟩
    intro x y
    cases sw <;> cases sy <;>
      simp only [profile, sgn, Bool.false_eq_true, Bool.not_true, Bool.not_false, if_false, if_true]
    · simpa using h x (-y)
    · exact h x y
    · simpa using h y (-x)
    · exact h y x
#print axioms twoTypes
end PrimeSquareOrient


namespace PrimeSquareOrient
structure Orientation where
  swap : Bool
  sx : Bool
  sy : Bool
  deriving DecidableEq

def xProfileSign (g : Orientation) (f h : Bool) : Bool :=
  xor g.sx (if g.swap then h else f)
def yProfileSign (g : Orientation) (f h : Bool) : Bool :=
  xor g.sy (if g.swap then f else h)
def detNegative (g : Orientation) : Bool :=
  xor g.swap (xor g.sx g.sy)

theorem sameSwapSameProfile (g k : Orientation) (f h : Bool)
    (hs : g.swap = k.swap)
    (hx : xProfileSign g f h = xProfileSign k f h)
    (hy : yProfileSign g f h = yProfileSign k f h) : g = k := by
  cases g with
  | mk a b c =>
    cases k with
    | mk d e j =>
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases j <;>
        cases f <;> cases h <;>
        simp_all [xProfileSign, yProfileSign]

theorem differentSwapOppositeDet (g k : Orientation) (f h : Bool)
    (hs : g.swap ≠ k.swap)
    (hx : xProfileSign g f h = xProfileSign k f h)
    (hy : yProfileSign g f h = yProfileSign k f h) :
    detNegative g ≠ detNegative k := by
  cases g with
  | mk a b c =>
    cases k with
    | mk d e j =>
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases j <;>
        cases f <;> cases h <;>
        simp_all [xProfileSign, yProfileSign, detNegative]

#print axioms sameSwapSameProfile
#print axioms differentSwapOppositeDet
end PrimeSquareOrient
namespace PrimeSquareOrient

def orientationForSigns (sw x y f h : Bool) : Orientation :=
  ⟨sw, xor x (if sw then h else f), xor y (if sw then f else h)⟩

theorem fixedProfileTwoTypes (g : Orientation) (x y f h : Bool)
    (hx : xProfileSign g f h = x)
    (hy : yProfileSign g f h = y) :
    g = orientationForSigns false x y f h ∨
    g = orientationForSigns true x y f h := by
  cases g with
  | mk sw sx sy =>
    cases sw <;> cases sx <;> cases sy <;> cases x <;> cases y <;>
      cases f <;> cases h <;>
      simp_all [xProfileSign, yProfileSign, orientationForSigns]

theorem twoFixedTypesOppositeDet (x y f h : Bool) :
    detNegative (orientationForSigns false x y f h) ≠
    detNegative (orientationForSigns true x y f h) := by
  cases x <;> cases y <;> cases f <;> cases h <;>
    simp [orientationForSigns, detNegative]

#print axioms fixedProfileTwoTypes
#print axioms twoFixedTypesOppositeDet
end PrimeSquareOrient

namespace PrimeSquare

theorem matchedAxisAlignment {R : Type} [Add R] [Sub R] [Mul R]
    (F H U V Ur Vr B : R) (eval : R → Int)
    (p a b : Int) (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=p) (ho : p % 2 = 1)
    (h : F*U + H*V = B) (hr : H*Ur + F*Vr = B)
    (rearrange : F*U + H*V = H*Ur + F*Vr →
      H*(V-Ur) = F*(Vr-U))
    (cancelCoprime : ∀ x y : R, H*x = F*y → ∃ z : R, x = F*z)
    (evalMul : ∀ x y : R, eval (x*y) = eval x * eval y)
    (evalSub : ∀ x y : R, eval (x-y) = eval x - eval y)
    (hF : eval F = p) (hV : eval V = b) (hUr : eval Ur = a) :
    a=0 ∨ b=0 :=
  axisAlignment F H U Ur V Vr B eval p a b hp ha hb hs ho h hr
    rearrange cancelCoprime evalMul evalSub hF hV hUr

end PrimeSquare

namespace PrimeSquareOrient

theorem fixedSigns (T : Int → Int → Prop) (sw sx sy : Bool) (x y : Int) :
    profile T sw sx sy x y ↔
    (profile T false sx sy x y ∧ sw = false) ∨
    (profile T false sx sy y x ∧ sw = true) := by
  cases sw <;> simp [profile]

end PrimeSquareOrient

#print axioms PrimeSquare.matchedAxisAlignment
#print axioms PrimeSquareOrient.fixedSigns



namespace PrimeSquare
theorem rearrangeMarginals
    {R : Type} [Add R] [Sub R] [Mul R]
    (cancelAdd : ∀ a b : R, (a+b)-a=b)
    (commSub : ∀ x a b : R, (x-a)-b=(x-b)-a)
    (mulSub : ∀ x a b : R, x*(a-b)=x*a-x*b)
    {F H Ux Uy Vx Vy : R}
    (he : F*Ux + H*Vx = H*Uy + F*Vy) :
    H*(Vx-Uy) = F*(Vy-Ux) := by
  have hh := congrArg (fun x => (x-F*Ux)-H*Uy) he
  change ((F*Ux+H*Vx)-F*Ux)-H*Uy =
    ((H*Uy+F*Vy)-F*Ux)-H*Uy at hh
  rw [cancelAdd, commSub (H*Uy+F*Vy), cancelAdd] at hh
  simpa only [mulSub] using hh
end PrimeSquare

#print axioms PrimeSquare.rearrangeMarginals


