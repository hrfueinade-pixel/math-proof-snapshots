import Mathlib
open scoped BigOperators
namespace ResidueTrial
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def fastChoose (n : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => fastChoose n k * (n-k)/(k+1)
theorem fastChoose_eq (n k : Nat) : fastChoose n k=n.choose k := by
 induction k with
 | zero => simp [fastChoose]
 | succ k ih =>
   rw [fastChoose,ih,← Nat.choose_succ_right_eq]
   exact Nat.mul_div_cancel _ (by omega)
def Newton : List (List Nat) := [[1, 254, 4, 248, 16, 224, 64, 128], [3, 5, 3, 5, 6, 6, 0, 4], [0, 0, 0, 0, 0, 0, 0, 0], [4001, 190, 3812, 376, 3280, 2656, 192, 3968], [4000, 96, 0, 3904, 128, 896, 512, 3840], [4001, 94, 4004, 184, 3280, 2784, 960, 3712], [13, 3, 13, 3, 4, 0, 6, 14], [0, 13, 6, 7, 12, 8, 8, 14], [0, 0, 13, 9, 14, 14, 10, 14], [0, 0, 0, 13, 12, 2, 12, 14]]
def Moduli : List Nat := [256, 8, 4096, 4096, 4096, 4096, 16, 16, 16, 16]
def sgn (i:Nat) : Int := if i%2=0 then 1 else -1
def sigW (j:Nat) : Int := [3,11,3,43,67,11,67,43].getD (j%8) 0
def ellW (j:Nat) : Int := [0,1,6,7,4,5,2,3].getD (j%8) 0
def cw (r i:Nat) : Int := if i%4=r then sigW (i/4) else 0
def lw (r i:Nat) : Int := if i%4=r then ellW (i/4) else 0
def coeff (r i:Nat) : Int :=
 if r=0 then sgn i else if r=1 then cw 0 i else if r<6 then
  32*(cw (r-2) i-cw 0 i)+(((r-2)%2:Nat):Int)*sgn i
 else 2*lw (r-6) i-cw (r-6) i
def m (r:Nat) : Int := (Moduli.getD r 1:Nat)
def c (r k:Nat) : Int := ((Newton.getD r []).getD k 0:Nat)
def RuleOK (r:Nat) : Prop := ∀ i:Fin 67,
 coeff r i.val % m r = (∑ k:Fin 8,c r k.val*(fastChoose i.val k.val:Int))%m r
theorem checked (r:Fin 10) : RuleOK r.val := by
 fin_cases r <;> unfold RuleOK <;> decide +kernel
theorem sumModEq {α:Type} (S:Finset α) (f g:α→Int) (n:Int)
 (h:∀ i∈S, f i ≡ g i [ZMOD n]) :
 (∑ i∈S,f i) ≡ (∑ i∈S,g i) [ZMOD n] := by
 classical
 induction S using Finset.induction_on with
 | empty => simp
 | @insert i S hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi]
   exact Int.ModEq.add (h i (by simp)) (ih (fun j hj=>h j (by simp [hj])))
theorem rulesZero (d:Fin 67→Int)
 (h:∀ k:Fin 8,(∑ i:Fin 67,(i.val.choose k.val:Int)*d i)=0) (r:Fin 10) :
 (∑ i:Fin 67,coeff r.val i.val*d i)%m r.val=0 := by
 have point (i:Fin 67) :
   coeff r.val i.val*d i ≡
     (∑ k:Fin 8,c r.val k.val*(i.val.choose k.val:Int))*d i [ZMOD m r.val] := by
   apply Int.ModEq.mul_right
   show coeff r.val i.val % m r.val =
     (∑ k:Fin 8,c r.val k.val*(i.val.choose k.val:Int)) % m r.val
   simpa only [fastChoose_eq] using checked r i
 have e:=sumModEq Finset.univ _ _ (m r.val) (fun i _=>point i)
 have z : (∑ i:Fin 67,(∑ k:Fin 8,c r.val k.val*(i.val.choose k.val:Int))*d i)=0 := by
   calc
    _ = ∑ k:Fin 8,c r.val k.val*(∑ i:Fin 67,(i.val.choose k.val:Int)*d i) := by
      simp_rw [Finset.sum_mul,Finset.mul_sum,Int.mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [h]
 change (∑ i:Fin 67,coeff r.val i.val*d i)%m r.val =
   (∑ i:Fin 67,(∑ k:Fin 8,c r.val k.val*(i.val.choose k.val:Int))*d i)%m r.val at e
 rwa [z,Int.zero_emod] at e

def C (d:Fin 67→Int) (r:Nat) := ∑ i:Fin 67,cw r i.val*d i
def L (d:Fin 67→Int) (r:Nat) := ∑ i:Fin 67,lw r i.val*d i
set_option maxHeartbeats 300000
lemma reduceEnd (a b l:Int) (ha:a%8=0) (hc:(32*(b-a))%4096=0) (hl:(2*l-b)%16=0) : b%128=8*((a%128)/8) ∧ l%8=(4*((a%128)/8))%8 := by
 have hc1:b%128=a%128 := by omega
 have hc2:a%128=8*((a%128)/8) := by omega
 have hl1:l%8=(b%128)/2%8 := by omega
 rw [hc1,hc2] at hl1
 constructor <;> omega
theorem common (d:Fin 67→Int) (hd:∀i, -1 ≤ d i ∧ d i ≤ 1)
 (h:∀ k:Fin 8,(∑ i:Fin 67,(i.val.choose k.val:Int)*d i)=0) :
 ∃ c : Int, 0 ≤ c ∧ c < 16 ∧ ∀ r:Fin 4,
    C d r.val % 128 = 8*c ∧ L d r.val % 8 = (4*c)%8 := by
 have hh:= rulesZero d h 0
 change (∑ i:Fin 67,sgn i.val*d i)%256=0 at hh
 have hs (i:Fin 67) : |sgn i.val*d i| ≤ 1 := by
   have := hd i
   rw [abs_le]
   unfold sgn
   split <;> simp only [one_mul,neg_one_mul] <;> omega
 have he : (∑ i:Fin 67,sgn i.val*d i) = 0 := by
   have ha : |∑ i:Fin 67,sgn i.val*d i| ≤ 67 := calc
    _ ≤ ∑ i:Fin 67,|sgn i.val*d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _:Fin 67,(1:Int) := Finset.sum_le_sum (fun i _ => hs i)
    _ = 67 := by simp
   rw [abs_le] at ha
   omega
 have hb:= rulesZero d h 1
 change C d 0 % 8 = 0 at hb
 refine ⟨(C d 0 % 128)/8, by omega, by omega, ?_⟩
 intro r
 have hc:=rulesZero d h ⟨r.val+2,by omega⟩
 have hl:=rulesZero d h ⟨r.val+6,by omega⟩
 have ec (i:Fin 67) : coeff (r.val+2) i.val*d i =
    32*(cw r.val i.val*d i-cw 0 i.val*d i)+ ((r.val%2:Nat):Int)*(sgn i.val*d i) := by
   simp only [coeff,if_neg (show r.val+2 ≠ 0 by omega),if_neg (show r.val+2 ≠ 1 by omega),
    if_pos (show r.val+2 < 6 by omega),Nat.add_sub_cancel]
   ring
 have el (i:Fin 67) : coeff (r.val+6) i.val*d i =
    2*(lw r.val i.val*d i)-cw r.val i.val*d i := by
   simp only [coeff,if_neg (show r.val+6 ≠ 0 by omega),if_neg (show r.val+6 ≠ 1 by omega),
    if_neg (show ¬ r.val+6 < 6 by omega),Nat.add_sub_cancel]
   ring
 have mc : m (r.val+2)=4096 := by fin_cases r <;> decide
 have ml : m (r.val+6)=16 := by fin_cases r <;> decide
 change (∑ i:Fin 67,coeff (r.val+2) i.val*d i)%m (r.val+2)=0 at hc
 change (∑ i:Fin 67,coeff (r.val+6) i.val*d i)%m (r.val+6)=0 at hl
 simp only [mc,ec,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,he,mul_zero,add_zero] at hc
 simp only [ml,el,Finset.sum_sub_distrib,← Finset.mul_sum] at hl
 change (32*(C d r.val-C d 0))%4096=0 at hc
 change (2*L d r.val-C d r.val)%16=0 at hl
 exact reduceEnd _ _ _ hb hc hl
#print axioms common
end ResidueTrial
