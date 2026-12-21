import TreeCover
namespace FiniteCover

def maskOf : List Nat → Nat
  | [] => 0
  | a::s => 2^a ||| maskOf s

theorem mask_bit (s : List Nat) (a : Nat) : (maskOf s).testBit a=true ↔ a∈s := by
  induction s with
  | nil => simp [maskOf]
  | cons b s ih =>
    simp only [maskOf,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact ⟨fun h=>h.elim (fun e=>Or.inl e.symm) Or.inr,fun h=>h.elim (fun e=>Or.inl e.symm) Or.inr⟩

theorem mask_perm {s t : List Nat} (p : s.Perm t) : maskOf s=maskOf t := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hs : (maskOf s).testBit i <;> cases ht : (maskOf t).testBit i <;> try rfl
  · have h := p.mem_iff.mpr ((mask_bit t i).mp ht)
    rw [(mask_bit s i).mpr h] at hs
    contradiction
  · have h := p.mem_iff.mp ((mask_bit s i).mp hs)
    rw [(mask_bit t i).mpr h] at ht
    contradiction

theorem mask_subset {s t : List Nat} (h : ∀ a∈s,a∈t) :
    maskOf s &&& maskOf t = maskOf s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hs : (maskOf s).testBit i
  · rfl
  · have ht := (mask_bit t i).mpr (h i ((mask_bit s i).mp hs))
    rw [ht]; rfl

theorem mask_remove {s t u : List Nat} (p : (s++t).Perm u)
    (disj : ∀ a∈s, a∉t) : maskOf u ^^^ maskOf s = maskOf t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hs : i∈s
  · have ht : i∉t := disj i hs
    have hu : i∈u := p.mem_iff.mp (by simp [hs])
    rw [(mask_bit u i).mpr hu,(mask_bit s i).mpr hs]
    cases hh : (maskOf t).testBit i
    · rfl
    · exact False.elim (ht ((mask_bit t i).mp hh))
  · cases hsb : (maskOf s).testBit i
    · simp only [Bool.xor_false]
      cases hu : (maskOf u).testBit i <;> cases ht : (maskOf t).testBit i <;> try rfl
      · have hb := p.mem_iff.mp (List.mem_append_right s ((mask_bit t i).mp ht))
        rw [(mask_bit u i).mpr hb] at hu
        contradiction
      · have hb := List.mem_append.mp (p.mem_iff.mpr ((mask_bit u i).mp hu))
        have hc := hb.resolve_left hs
        rw [(mask_bit t i).mpr hc] at ht
        contradiction
    · exact False.elim (hs ((mask_bit s i).mp hsb))

def maskOptions (cs : List Nat) (rem pivot : Nat) : List Nat :=
  cs.filter (fun c=> c.testBit pivot && decide (c &&& rem=c))

def checkMask (cs : List Nat) : Nat → Nat → RejectTree Nat → Bool
  | 0, _, _ => false
  | k+1, rem, .node a kids =>
    let opts := maskOptions cs rem a
    rem.testBit a && decide (opts.length=kids.length) &&
      (opts.zip kids).all (fun (c,tree)=>checkMask cs k (rem ^^^ c) tree)

theorem checkMask_reject (cs : List Nat) (fuel : Nat)
    (rem : List Nat) (tree : RejectTree Nat) (ts : List (List Nat))
    (nr : rem.Nodup) (cov : ts.flatten.Perm rem)
    (cand : ∀ t∈ts, maskOf t∈cs)
    (checked : checkMask cs fuel (maskOf rem) tree=true) : False := by
  induction fuel generalizing rem tree ts with
  | zero => simp [checkMask] at checked
  | succ k ih =>
    cases tree with
    | node a kids =>
      let opts := maskOptions cs (maskOf rem) a
      change ((maskOf rem).testBit a && decide (opts.length=kids.length) &&
        (opts.zip kids).all (fun (c,tree)=>checkMask cs k (maskOf rem ^^^ c) tree))=true at checked
      have h := Bool.and_eq_true_iff.mp checked
      have ha := Bool.and_eq_true_iff.mp h.1
      have hx : a∈ts.flatten := cov.mem_iff.mpr ((mask_bit rem a).mp ha.1)
      obtain ⟨t, ht, hxt⟩ := List.mem_flatten.mp hx
      obtain ⟨rest,prest,hrest⟩ := extract t ts ht
      have p := prest.flatten
      simp only [List.flatten_cons] at p
      have pp := p.symm.trans cov
      have nn : (t ++ rest.flatten).Nodup :=
        p.nodup_iff.mp (cov.nodup_iff.mpr nr)
      have disj := List.pairwise_append.mp nn
      have subt : ∀ b∈t,b∈rem := by
        intro b hb
        exact cov.mem_iff.mp (List.mem_flatten.mpr ⟨t,ht,hb⟩)
      have optmem : maskOf t∈opts := by
        apply List.mem_filter.mpr
        exact ⟨cand t ht,by rw [(mask_bit t a).mpr hxt,mask_subset subt];simp⟩
      obtain ⟨kid,hkid⟩ := zip_cover_left opts kids (of_decide_eq_true ha.2) (maskOf t) optmem
      have rec := List.all_eq_true.mp h.2 (maskOf t,kid) hkid
      have hd : ∀ b∈t,b∉rest.flatten := by
        intro b hb hh
        exact disj.2.2 b hb b hh rfl
      have hrem : maskOf rem ^^^ maskOf t=maskOf rest.flatten := mask_remove pp hd
      change checkMask cs k (maskOf rem ^^^ maskOf t) kid=true at rec
      rw [hrem] at rec
      exact ih _ kid rest disj.2.1 (List.Perm.refl _) (fun b hb=>cand b (hrest b hb)) rec

#print axioms checkMask_reject
end FiniteCover
