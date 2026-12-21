
-- Transport
import Lean
namespace AlternatingRake

abbrev Pt := Nat × Nat
def ad (x y : Nat) : Nat := (x-y)+(y-x)
def dist (u v : Pt) : Nat :=
  if u.1 = v.1 then ad u.2 v.2 else ad u.1 v.1+u.2+v.2

def shift (s : Nat) (u : Pt) : Pt := (u.1+s,u.2)
def project (last h : Nat) (u : Pt) : Pt :=
  if last < u.1 then (last,0) else (u.1,min u.2 h)

theorem dist_shift (s : Nat) (u v : Pt) :
    dist (shift s u) (shift s v) = dist u v := by
  rcases u with ⟨x,d⟩
  rcases v with ⟨y,e⟩
  by_cases q : x = y
  · simp [dist, shift, q]
  · have hne : x+s ≠ y+s := by omega
    simp [dist, shift, ad, q, hne]
    omega

/-- Truncating the spine or shortening teeth does not hurt coverage
    of a retained vertex when a center is projected back. -/
theorem dist_project (last h : Nat) (center target : Pt)
    (hx : target.1 ≤ last) (hd : target.2 ≤ h) :
    dist (project last h center) target ≤ dist center target := by
  rcases center with ⟨x,d⟩
  rcases target with ⟨y,e⟩
  simp only at hx hd
  have insideY : ¬ last < y := by omega
  by_cases outside : last < x
  · have diff : x ≠ y := by omega
    simp only [project, if_pos outside, dist, if_neg diff, Prod.fst, Prod.snd]
    by_cases eqend : last = y <;> simp [eqend, ad] <;> omega
  · by_cases same : x = y <;> by_cases small : d ≤ h <;>
      simp [project, outside, insideY, dist, same, ad, Nat.min_def, small] <;> omega

abbrev Balls := List (Pt × Nat)
def Covers (p : Pt → Prop) (balls : Balls) : Prop :=
  ∀ v, p v → ∃ e ∈ balls, dist e.1 v ≤ e.2

theorem project_cover (p : Pt → Prop) (balls : Balls) (last h : Nat)
    (bounds : ∀ v, p v → v.1 ≤ last ∧ v.2 ≤ h) (covered : Covers p balls) :
    Covers p (balls.map (fun e => (project last h e.1,e.2))) := by
  intro v hv
  obtain ⟨e, m, reach⟩ := covered v hv
  obtain ⟨hx,hd⟩ := bounds v hv
  exact ⟨_, List.mem_map.mpr ⟨e,m,rfl⟩,
     Nat.le_trans (dist_project last h e.1 v hx hd) reach⟩

def RakePoint (gate : Nat → Prop) (last h : Nat) (v : Pt) : Prop :=
  v.1 ≤ last ∧ v.2 ≤ h ∧ (v.2 = 0 ∨ gate v.1)

theorem project_point (gate : Nat → Prop) (last h : Nat) (u : Pt)
    (old : u.2 = 0 ∨ gate u.1) : RakePoint gate last h (project last h u) := by
  rcases u with ⟨x,d⟩
  by_cases far : last < x
  · simp [RakePoint, project, far]
  · have hx : x ≤ last := by omega
    simp only [RakePoint, project, if_neg far, Prod.fst, Prod.snd]
    refine ⟨hx, Nat.min_le_right _ _, ?_⟩
    rcases old with zero | yes
    · exact Or.inl (by simpa using congrArg (fun z : Nat => min z h) zero)
    · exact Or.inr yes

@[simp] theorem project_radii (last h : Nat) (balls : Balls) :
    (balls.map (fun e => (project last h e.1,e.2))).map Prod.snd =
      balls.map Prod.snd := by
  induction balls <;> simp [*]

#print axioms project_point
#print axioms project_radii
#print axioms dist_shift
#print axioms dist_project
#print axioms project_cover
end AlternatingRake

-- Combine
namespace AlternatingRake

def shiftBalls (s : Nat) (balls : Balls) : Balls :=
  balls.map (fun e => (shift s e.1, e.2))

@[simp] theorem shift_radii (s : Nat) (balls : Balls) :
    (shiftBalls s balls).map Prod.snd = balls.map Prod.snd := by
  induction balls <;> simp [shiftBalls, *]

theorem radius_nodup_join (xs ys : List Nat) (k : Nat)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (above : ∀ x ∈ xs, k ≤ x) (below : ∀ y ∈ ys, y < k) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    obtain ⟨notin, distinct⟩ := List.nodup_cons.mp hx
    have front : k ≤ x := above x (by simp)
    have tail : ∀ y ∈ xs, k ≤ y := fun y hy => above y (by simp [hy])
    apply List.nodup_cons.mpr
    refine ⟨?_, ih distinct tail⟩
    intro member
    rcases List.mem_append.mp member with inside | inside
    · exact notin inside
    · have lt := below x inside
      omega

theorem cover_join (p q : Pt → Prop) (prefixBalls suffixBalls : Balls) (s : Nat)
    (hp : Covers p prefixBalls) (hq : Covers q suffixBalls) :
    Covers (fun v => p v ∨ ∃ u, q u ∧ v = shift s u)
      (prefixBalls ++ shiftBalls s suffixBalls) := by
  intro v hv
  rcases hv with pv | ⟨u, qu, rfl⟩
  · obtain ⟨ball, hm, hd⟩ := hp v pv
    exact ⟨ball, List.mem_append_left _ hm, hd⟩
  · obtain ⟨ball, hm, hd⟩ := hq u qu
    refine ⟨(shift s ball.1, ball.2), List.mem_append_right _ ?_, ?_⟩
    · exact List.mem_map.mpr ⟨ball, hm, rfl⟩
    · simpa only [dist_shift] using hd

theorem cover_join_distinct (p q : Pt → Prop) (prefixBalls suffixBalls : Balls)
    (s k : Nat) (hp : Covers p prefixBalls) (hq : Covers q suffixBalls)
    (hx : (prefixBalls.map Prod.snd).Nodup) (hy : (suffixBalls.map Prod.snd).Nodup)
    (above : ∀ x ∈ prefixBalls.map Prod.snd, k ≤ x)
    (below : ∀ y ∈ suffixBalls.map Prod.snd, y < k) :
    let balls := prefixBalls ++ shiftBalls s suffixBalls
    Covers (fun v => p v ∨ ∃ u, q u ∧ v = shift s u) balls ∧
      (balls.map Prod.snd).Nodup := by
  dsimp
  refine ⟨cover_join p q prefixBalls suffixBalls s hp hq, ?_⟩
  simpa only [List.map_append, shift_radii] using
    radius_nodup_join _ _ k hx hy above below

#print axioms cover_join_distinct
end AlternatingRake

-- Split
namespace AlternatingRake

theorem shift_rake_point (gate tailGate : Nat → Prop) (last h s : Nat)
    (hs : s ≤ last)
    (agree : ∀ x ≤ last - s, tailGate x ↔ gate (x+s))
    (u : Pt) :
    RakePoint tailGate (last-s) h u ↔ RakePoint gate last h (shift s u) := by
  rcases u with ⟨x,d⟩
  simp only [RakePoint, shift, Prod.fst, Prod.snd]
  constructor
  · rintro ⟨hx,hd,hh⟩
    exact ⟨by omega, hd, hh.imp_right (agree x hx).mp⟩
  · rintro ⟨hx,hd,hh⟩
    have hx' : x ≤ last-s := by omega
    exact ⟨hx', hd, hh.imp_right (agree x hx').mpr⟩

/-- The cut takes effect at the first retained gate. A divider immediately
    before that gate belongs to the prefix; it is not duplicated. -/
theorem rake_point_split (gate tailGate : Nat → Prop) (last h s : Nat)
    (hs : s ≤ last)
    (agree : ∀ x ≤ last-s, tailGate x ↔ gate (x+s))
    (v : Pt) :
    RakePoint gate last h v ↔
      (RakePoint gate last h v ∧ v.1 < s) ∨
        ∃ u, RakePoint tailGate (last-s) h u ∧ v = shift s u := by
  constructor
  · intro hv
    by_cases hlt : v.1 < s
    · exact Or.inl ⟨hv,hlt⟩
    · have he : v = shift s (v.1-s, v.2) := by
        apply Prod.ext
        · change v.1 = v.1-s+s
          omega
        · rfl
      refine Or.inr ⟨_, (shift_rake_point gate tailGate last h s hs agree _).mpr ?_, he⟩
      rwa [← he]
  · rintro (⟨hv,_⟩ | ⟨u,hu,rfl⟩)
    · exact hv
    · exact (shift_rake_point gate tailGate last h s hs agree u).mp hu

theorem covers_rake_from_split (gate tailGate : Nat → Prop) (last h s : Nat)
    (hs : s ≤ last) (agree : ∀ x ≤ last-s, tailGate x ↔ gate (x+s))
    (a b : Balls)
    (prefixCover : Covers (fun v => RakePoint gate last h v ∧ v.1 < s) a)
    (suffixCover : Covers (RakePoint tailGate (last-s) h) b) :
    Covers (RakePoint gate last h) (a ++ shiftBalls s b) := by
  intro v hv
  exact cover_join _ _ a b s prefixCover suffixCover v
    ((rake_point_split gate tailGate last h s hs agree v).mp hv)

#print axioms covers_rake_from_split
end AlternatingRake

-- Gates
namespace AlternatingRake

/-- false starts with gap 1, true starts with gap 2. -/
def gapStart (phase : Bool) : Nat := if phase then 2 else 1
def gateAt (phase : Bool) (j : Nat) : Nat :=
  3 * (j / 2) + (j % 2) * gapStart phase
def phaseAfter (phase : Bool) (j : Nat) : Bool :=
  if j % 2 = 0 then phase else !phase
def IsGate (phase : Bool) (x : Nat) : Prop :=
  x % 3 = 0 ∨ x % 3 = gapStart phase

theorem gateAt_isGate (phase : Bool) (j : Nat) :
    IsGate phase (gateAt phase j) := by
  cases phase <;> simp [IsGate, gateAt, gapStart] <;> omega

theorem gate_suffix (phase : Bool) (j x : Nat) :
    IsGate (phaseAfter phase j) x ↔ IsGate phase (x + gateAt phase j) := by
  cases phase <;> by_cases even : j % 2 = 0 <;>
    simp [IsGate, phaseAfter, gapStart, gateAt, even] <;> omega

theorem gateAt_translate (phase : Bool) (j t : Nat) :
    gateAt (phaseAfter phase j) t + gateAt phase j = gateAt phase (j+t) := by
  cases phase <;> by_cases even : j % 2 = 0 <;>
    simp [phaseAfter, gapStart, gateAt, even] <;> omega

theorem covers_alternating_from_split (phase : Bool) (j last h : Nat)
    (hs : gateAt phase j ≤ last) (a b : Balls)
    (prefixCover : Covers
      (fun v => RakePoint (IsGate phase) last h v ∧ v.1 < gateAt phase j) a)
    (suffixCover : Covers
      (RakePoint (IsGate (phaseAfter phase j)) (last - gateAt phase j) h) b) :
    Covers (RakePoint (IsGate phase) last h) (a ++ shiftBalls (gateAt phase j) b) :=
  covers_rake_from_split _ _ last h _ hs (fun x _ => gate_suffix phase j x)
    a b prefixCover suffixCover

#print axioms gateAt_translate
#print axioms covers_alternating_from_split
end AlternatingRake

-- Order
namespace AlternatingRake

/-- One spine vertex per coordinate, plus h off-spine vertices per gate.
    The parameter t is the index of the last gate (so there are t+1 gates). -/
def spineSize (phase : Bool) (t : Nat) : Nat := gateAt phase t + 1
def rakeOrder (phase : Bool) (h t : Nat) : Nat := spineSize phase t + (t+1)*h

theorem spine_bounds (phase : Bool) (t : Nat) :
    2*spineSize phase t ≤ 3*(t+1) ∧ 3*(t+1) ≤ 2*spineSize phase t + 2 := by
  cases phase <;> simp [spineSize, gateAt, gapStart] <;> omega

theorem gateAt_ge_index (phase : Bool) (j : Nat) :
    j ≤ gateAt phase j := by
  cases phase <;> simp [gateAt, gapStart] <;> omega

theorem order_split (phase : Bool) (h j t : Nat) :
    rakeOrder phase h (j+t) =
      rakeOrder (phaseAfter phase j) h t + (gateAt phase j + j*h) := by
  have eq := gateAt_translate phase j t
  have teeth : (j+t+1)*h = j*h+(t+1)*h := by
    rw [show j+t+1 = j+(t+1) by omega, Nat.add_mul]
  unfold rakeOrder spineSize
  omega

theorem order_split_budget (phase : Bool) (h j t cap old : Nat)
    (total : rakeOrder phase h (j+t) ≤ old)
    (drop : old ≤ cap + j*(h+1)) :
    rakeOrder (phaseAfter phase j) h t ≤ cap := by
  rw [order_split] at total
  rw [Nat.mul_add, Nat.mul_one] at drop
  have credit := gateAt_ge_index phase j
  omega

#print axioms spine_bounds
#print axioms order_split_budget
end AlternatingRake

-- Triple

namespace AlternatingRake

def spineDist (a b : Nat) : Nat := (a-b)+(b-a)

/-- Both phase choices, including the outgoing divider if present. -/
theorem triple_cover (h p x depth : Nat) (phase : p ≤ 1) (hd : depth ≤ h)
    (vertex : x = 0 ∨ x = 1+p ∨ x = 3 ∨ (x ≤ 3+p ∧ depth = 0)) :
    spineDist x (1+p) + depth ≤ h+2 := by
  unfold spineDist
  rcases vertex with q | q | q | ⟨hx,hz⟩ <;> omega

/-- Top radii k-b,…,k-1 suffice for the triples. -/
theorem top_radius (h k b i : Nat) (room : h+b+2 ≤ k) (hi : i < b) :
    h+2 ≤ k-1-i ∧ k-1-i < k := by omega

private theorem square_expand (b c : Nat) :
    (b+c)*(b+c) = c*c + b*(b+2*c) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm b 2, Nat.mul_assoc,
    Nat.mul_left_comm b 2, Nat.two_mul]
  simp only [Nat.mul_add, Nat.mul_comm b c]
  ac_rfl

theorem square_budget (n removed k b h : Nat) (hb : b ≤ k)
    (hn : n ≤ k*k) (hc : removed ≥ b*(3*(h+1)))
    (hs : 2*k-b ≤ 3*(h+1)) : n-removed ≤ (k-b)*(k-b) := by
  have hk : k = b+(k-b) := by omega
  have hd : 2*k-b = b+2*(k-b) := by omega
  have ex := square_expand b (k-b)
  have total : k*k = (k-b)*(k-b)+b*(2*k-b) := by
    rw [hd]
    calc
      k*k = (b+(k-b))*(b+(k-b)) := congrArg (fun z : Nat => z * z) hk
      _ = _ := ex
  have need := Nat.mul_le_mul_left b hs
  omega

theorem triple_count (k h m : Nat) (hm : k < m) (two : m < 2*k)
    (hk : 7 ≤ k) (bound : m-k ≤ 2*(k-h)-4) (gap : h+2 ≤ k) :
    let b := (m-k+1)/2
    0 < b ∧ 3*b ≤ m ∧ h+b+2 ≤ k := by omega

#print axioms triple_count
#print axioms triple_cover
#print axioms top_radius
#print axioms square_budget
end AlternatingRake

-- TripleGlue
namespace AlternatingRake

theorem triple_prefix (phase : Bool) (h last r : Nat) (hr : h+2 ≤ r) :
    Covers (fun v => RakePoint (IsGate phase) last h v ∧ v.1 < gateAt phase 3)
      [((gapStart phase,0), r)] := by
  rintro ⟨x,d⟩ ⟨⟨_, hd, hv⟩, hx⟩
  have allow : x = 0 ∨ x = gapStart phase ∨ x = 3 ∨
      (x ≤ 2 + gapStart phase ∧ d = 0) := by
    cases phase <;> simp [gateAt, gapStart, IsGate] at hx hv ⊢ <;> omega
  have reach : ad x (gapStart phase) + d ≤ h+2 := by
    cases phase
    · exact triple_cover h 0 x d (by decide) hd allow
    · exact triple_cover h 1 x d (by decide) hd allow
  refine ⟨((gapStart phase,0),r), by simp, Nat.le_trans ?_ hr⟩
  change dist (gapStart phase, 0) (x,d) ≤ h+2
  unfold dist
  split <;> simp_all [ad] <;> omega

theorem triple_prepend (phase : Bool) (h last r : Nat) (balls : Balls)
    (hr : h+2 ≤ r) (hl : gateAt phase 3 ≤ last)
    (tail : Covers (RakePoint (IsGate (phaseAfter phase 3)) (last-gateAt phase 3) h) balls)
    (nd : (balls.map Prod.snd).Nodup)
    (smaller : ∀ y ∈ balls.map Prod.snd, y < r) :
    let joined := ((gapStart phase,0),r) :: shiftBalls (gateAt phase 3) balls
    Covers (RakePoint (IsGate phase) last h) joined ∧ (joined.map Prod.snd).Nodup := by
  dsimp
  constructor
  · exact covers_alternating_from_split phase 3 last h hl _ balls
      (triple_prefix phase h last r hr) tail
  · simp only [List.map_cons, shift_radii, List.nodup_cons]
    exact ⟨fun hm => (Nat.lt_irrefl r) (smaller r hm), nd⟩

#print axioms triple_prepend
end AlternatingRake

-- TripleIterate
namespace AlternatingRake

def HasCover (phase : Bool) (h t k : Nat) : Prop :=
  ∃ balls : Balls, Covers (RakePoint (IsGate phase) (gateAt phase t) h) balls ∧
    (balls.map Prod.snd).Nodup ∧ ∀ r ∈ balls.map Prod.snd, r < k

theorem phaseAfter_add (p : Bool) (x y : Nat) :
    phaseAfter (phaseAfter p x) y = phaseAfter p (x+y) := by
  cases p <;> by_cases hx : x%2=0 <;> by_cases hy : y%2=0 <;>
    by_cases hz : (x+y)%2=0 <;> simp [phaseAfter,hx,hy,hz] <;> omega

theorem extend_three (p : Bool) (h t k : Nat)
    (room : h+2 ≤ k) (tail : HasCover (phaseAfter p 3) h t k) :
    HasCover p h (3+t) (k+1) := by
  obtain ⟨balls, cov, nd, bounded⟩ := tail
  have g := gateAt_translate p 3 t
  have hl : gateAt p 3 ≤ gateAt p (3+t) := by omega
  have last : gateAt p (3+t) - gateAt p 3 = gateAt (phaseAfter p 3) t := by omega
  have join := triple_prepend p h (gateAt p (3+t)) k balls room hl (by rwa [last]) nd bounded
  refine ⟨_, join.1, join.2, ?_⟩
  intro r mem
  simp only [List.map_cons, shift_radii, List.mem_cons] at mem
  rcases mem with rfl | hm
  · omega
  · have := bounded r hm
    omega

theorem extend_triples (b : Nat) (p : Bool) (h t k : Nat)
    (room : h+2 ≤ k)
    (tail : HasCover (phaseAfter p (3*b)) h t k) :
    HasCover p h (3*b+t) (k+b) := by
  induction b generalizing p with
  | zero => simpa [phaseAfter] using tail
  | succ b ih =>
    have count : 3*(b+1) = 3+3*b := by omega
    have small : HasCover (phaseAfter (phaseAfter p 3) (3*b)) h t k := by
      rwa [phaseAfter_add, ← count]
    have mid := ih (phaseAfter p 3) small
    have high := extend_three p h (3*b+t) (k+b) (by omega) mid
    have idx : 3+(3*b+t) = 3*(b+1)+t := by omega
    rwa [idx, Nat.add_assoc] at high

#print axioms extend_triples
end AlternatingRake

-- TripleBudget
namespace AlternatingRake

theorem triple_suffix_order (p : Bool) (h t k b : Nat) (hb : b ≤ k)
    (order : rakeOrder p h (3*b+t) ≤ k*k)
    (cost : 2*k-b ≤ 3*(h+1)) :
    rakeOrder (phaseAfter p (3*b)) h t ≤ (k-b)*(k-b) := by
  let drop := gateAt p (3*b) + (3*b)*h
  have eq := order_split p h (3*b) t
  have sub : rakeOrder p h (3*b+t) - drop = rakeOrder (phaseAfter p (3*b)) h t := by
    dsimp [drop]
    omega
  have credit : b*(3*(h+1)) ≤ drop := by
    have gates := gateAt_ge_index p (3*b)
    have x : b*(3*(h+1)) = (3*b)*h + 3*b := by
      rw [← Nat.mul_assoc, Nat.mul_comm b 3, Nat.mul_add, Nat.mul_one]
    dsimp [drop]
    omega
  rw [← sub]
  exact square_budget _ drop k b h hb order credit cost

theorem reduce_triple_budget (p : Bool) (h t k b : Nat)
    (room : h+b+2 ≤ k)
    (order : rakeOrder p h (3*b+t) ≤ k*k)
    (cost : 2*k-b ≤ 3*(h+1))
    (inductionCover : rakeOrder (phaseAfter p (3*b)) h t ≤ (k-b)*(k-b) →
      HasCover (phaseAfter p (3*b)) h t (k-b)) :
    HasCover p h (3*b+t) k := by
  have hb : b ≤ k := by omega
  have suffix := inductionCover (triple_suffix_order p h t k b hb order cost)
  have combined := extend_triples b p h t (k-b) (by omega) suffix
  rwa [Nat.sub_add_cancel hb] at combined

#print axioms reduce_triple_budget
end AlternatingRake

-- Spine
namespace AlternatingRake

def spineBalls (last h : Nat) : Nat → Balls
  | 0 => []
  | i+1 => ((min last (i*i+i),0),h+i) :: spineBalls last h i

theorem spineBalls_cover (last h i : Nat) :
    Covers (fun v => v.1 ≤ last ∧ v.2 ≤ h ∧ v.1 < i*i)
      (spineBalls last h i) := by
  induction i with
  | zero =>
    rintro v ⟨_,_, hx⟩
    simp at hx
  | succ i ih =>
    rintro ⟨x,d⟩ ⟨hl,hd,hx⟩
    change x ≤ last at hl
    change d ≤ h at hd
    change x < (i+1)*(i+1) at hx
    by_cases lo : x < i*i
    · obtain ⟨e, mem, reaches⟩ := ih (x,d) ⟨hl,hd,lo⟩
      exact ⟨e, by simpa [spineBalls] using Or.inr mem, reaches⟩
    · have sq : (i+1)*(i+1) = i*i+2*i+1 := by
        simp [Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm]
      have near : ad (min last (i*i+i)) x ≤ i := by
        unfold ad
        by_cases c : last ≤ i*i+i <;> simp [Nat.min_def,c] <;> omega
      refine ⟨((min last (i*i+i),0),h+i), by simp [spineBalls], ?_⟩
      change dist (min last (i*i+i),0) (x,d) ≤ h+i
      simp only [dist, Prod.fst, Prod.snd]
      split <;> simp [ad] at * <;> omega

theorem spineBalls_radii (last h i : Nat) :
    ((spineBalls last h i).map Prod.snd).Nodup ∧
    ∀ r ∈ (spineBalls last h i).map Prod.snd, r < h+i := by
  induction i with
  | zero => simp [spineBalls]
  | succ i ih =>
    simp only [spineBalls, List.map_cons, List.nodup_cons, List.mem_cons]
    refine ⟨⟨fun hm => (Nat.lt_irrefl _) (ih.2 _ hm),ih.1⟩,?_⟩
    intro r mem
    rcases mem with rfl | inside
    · omega
    · have := ih.2 r inside
      omega

theorem spine_tile_cover (gate : Nat → Prop) (last h k : Nat)
    (hh : h ≤ k) (short : last+1 ≤ (k-h)*(k-h)) :
    ∃ balls : Balls, Covers (RakePoint gate last h) balls ∧
    (balls.map Prod.snd).Nodup ∧ ∀ r ∈ balls.map Prod.snd, r < k := by
  have rr := spineBalls_radii last h (k-h)
  refine ⟨_, ?_, rr.1, ?_⟩
  · intro v hv
    exact spineBalls_cover last h (k-h) v ⟨hv.1,hv.2.1, by have := hv.1; omega⟩
  · intro r hr
    have := rr.2 r hr
    omega

#print axioms spine_tile_cover
end AlternatingRake

-- StripCost
namespace AlternatingRake

private theorem cost_poly (a c : Nat) :
    2*(a+6)*(a+10+c)*(a+10+c) =
      3*(3*a+20+c)*(3*a+20+c) +
      (80*a + 25*a*a + 2*a*a*a + c*(120+46*a+4*a*a) + c*c*(9+2*a)) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  simp only [Nat.reduceMul, ← Nat.mul_assoc]
  omega

theorem short_threshold (h d k : Nat) (hh : 5 ≤ h)
    (hk : k = h+d) (hd : h+5 ≤ 2*d) :
    3*k*k ≤ 2*(h+1)*d*d := by
  let a := h-5
  let c := 2*d-(h+5)
  have x : a+6 = h+1 := by dsimp [a]; omega
  have y : a+10+c = 2*d := by dsimp [a,c]; omega
  have z : 3*a+20+c = 2*k := by dsimp [a,c]; omega
  have q := cost_poly a c
  rw [x,y,z] at q
  have l : 2*(h+1)*(2*d)*(2*d) = 4*(2*(h+1)*d*d) := by
    change 2*(h+1)*(2*d)*(2*d) = (2*2)*(2*(h+1)*d*d)
    ac_rfl
  have r : 3*(2*k)*(2*k) = 4*(3*k*k) := by
    change 3*(2*k)*(2*k) = (2*2)*(3*k*k)
    ac_rfl
  rw [l,r] at q
  omega

theorem short_threshold_spine (h d k s : Nat) (hh : 5 ≤ h)
    (hk : k = h+d) (hd : h+5 ≤ 2*d)
    (orderBound : 2*(h+1)*s ≤ 3*k*k) :
    s ≤ d*d := by
  have combine := Nat.le_trans orderBound (short_threshold h d k hh hk hd)
  have right : 2*(h+1)*d*d = (2*(h+1))*(d*d) := Nat.mul_assoc ..
  rw [right] at combine
  exact Nat.le_of_mul_le_mul_left combine (by omega)

#print axioms short_threshold_spine
end AlternatingRake

-- ShortCount
namespace AlternatingRake

private theorem expand_excess (u a : Nat) :
    (4*u+6+a)*(2*u+9+2*a) =
      2*(2*u+5+a)*(2*u+5+a)+4+8*u+a*(1+2*u) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  simp only [Nat.reduceMul, ← Nat.mul_assoc]
  omega

theorem excess_count (h d k m : Nat) (hd : 2 ≤ d) (tall : d < h)
    (hk : k = h+d) (order : m*(2*h+3) ≤ 2*k*k+2) :
    m-k ≤ 2*d-4 := by
  let u := d-2
  let a := h-d-1
  have size : 4*u+6+a = k+2*d-3 := by dsimp [u,a]; omega
  have factor : 2*u+9+2*a = 2*h+3 := by dsimp [u,a]; omega
  have budget : 2*u+5+a = k := by dsimp [u,a]; omega
  have eq := expand_excess u a
  rw [size,factor,budget] at eq
  apply Classical.byContradiction
  intro outside
  have z : k+2*d-3 ≤ m := by omega
  have le := Nat.mul_le_mul_right (2*h+3) z
  omega

theorem short_triplet_count (h d k m : Nat) (hd : 2 ≤ d)
    (tall : d < h) (hk : k = h+d) (large : 7 ≤ k)
    (hm : k < m) (ceiling : m < 2*k)
    (order : m*(2*h+3) ≤ 2*k*k+2) :
    let b := (m-k+1)/2
    0 < b ∧ 3*b < m ∧ h+b+2 ≤ k := by
  have := excess_count h d k m hd tall hk order
  dsimp
  omega

#print axioms short_triplet_count
end AlternatingRake

-- FallbackPart
namespace AlternatingRake

theorem short_cost_or_cover (p : Bool) (h t k b : Nat) (hh : 5 ≤ h)
    (height : h ≤ k) (positive : 0 < b) (order : rakeOrder p h t ≤ k*k) :
    2*k-b ≤ 3*(h+1) ∨ HasCover p h t k := by
  by_cases affordable : 2*k-b ≤ 3*(h+1)
  · exact Or.inl affordable
  · apply Or.inr
    have s := (spine_bounds p t).1
    have scaled := Nat.mul_le_mul_right h s
    have bound : 2*(h+1)*spineSize p t ≤ 3*k*k := by
      have expanded : 2*(h+1)*spineSize p t = 2*spineSize p t + (2*spineSize p t)*h := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        ac_rfl
      have top := Nat.mul_le_mul_left 3 order
      unfold rakeOrder at top
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at top
      rw [expanded]
      omega
    have spine := short_threshold_spine h (k-h) k (spineSize p t)
      hh (by omega) (by omega) bound
    exact spine_tile_cover (IsGate p) (gateAt p t) h k height spine

#print axioms short_cost_or_cover
end AlternatingRake

-- ManyShortPart
namespace AlternatingRake

theorem many_short_cover (p : Bool) (h t k : Nat) (height : 5 ≤ h)
    (short : h+2 ≤ k) (many : k < t+1)
    (order : rakeOrder p h t ≤ k*k)
    (ih : ∀ k' < k, ∀ q s, rakeOrder q h s ≤ k'*k' → HasCover q h s k') :
    HasCover p h t k := by
  let d := k-h
  have eqk : k = h+d := by dsimp [d]; omega
  have bd := spine_bounds p t
  by_cases flat : h ≤ d
  · have kk : k ≤ 2*d := by omega
    have step1 := Nat.mul_le_mul kk kk
    have sq : (2*d)*(2*d) = 4*(d*d) := by
      change (2*d)*(2*d) = (2*2)*(d*d)
      ac_rfl
    have mul := Nat.mul_le_mul_right (d*d) (show 12 ≤ 2*(h+1) by omega)
    have scale := Nat.mul_le_mul_right h bd.1
    have total := Nat.mul_le_mul_left 3 order
    unfold rakeOrder at total
    rw [Nat.mul_add, ← Nat.mul_assoc] at total
    have expanded : (2*(h+1))*spineSize p t =
        2*spineSize p t + (2*spineSize p t)*h := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      ac_rfl
    have le : (2*(h+1))*spineSize p t ≤ (2*(h+1))*(d*d) := by
      rw [expanded]
      omega
    have ls := Nat.le_of_mul_le_mul_left le (by omega)
    exact spine_tile_cover (IsGate p) (gateAt p t) h k (by omega) ls
  · have tall : d < h := by omega
    have scale := Nat.mul_le_mul_left 2 order
    unfold rakeOrder at scale
    rw [Nat.mul_add, ← Nat.mul_assoc] at scale
    have out : (t+1)*(2*h+3) = (2*(t+1))*h + 3*(t+1) := by
      rw [Nat.mul_add]
      ac_rfl
    have up : (2*(t+1))*h + 2*spineSize p t ≤ (2*k)*k := by
      rw [Nat.add_comm, Nat.mul_assoc 2 k k]
      simpa only [Nat.mul_assoc] using scale
    have baseOrder : (t+1)*(2*h+3) ≤ 2*k*k+2 := by rw [out]; omega
    have mh : (t+1)*h ≤ k*k := by
      have o := order
      unfold rakeOrder at o
      omega
    have few : t+1 < 2*k := by
      apply Classical.byContradiction
      intro neg
      have x := Nat.mul_le_mul_right h (show 2*k ≤ t+1 by omega)
      have y := Nat.mul_le_mul_left k (show k+1 ≤ 2*h by omega)
      rw [Nat.mul_add,Nat.mul_one] at y
      have z : k*(2*h) = (2*k)*h := by ac_rfl
      omega
    let b := (t+1-k+1)/2
    have count : 0 < b ∧ 3*b < t+1 ∧ h+b+2 ≤ k :=
      short_triplet_count h d k (t+1) (by dsimp [d]; omega) tall eqk
        (by omega) many few (by simpa [Nat.mul_assoc] using baseOrder)
    rcases short_cost_or_cover p h t k b height (by omega) count.1 order with cost | done
    · let rem := t-3*b
      have idx : 3*b+rem = t := by dsimp [rem]; omega
      have cover := reduce_triple_budget p h rem k b count.2.2 (by rwa [idx]) cost
        (fun small => ih (k-b) (by omega) (phaseAfter p (3*b)) rem small)
      rwa [idx] at cover
    · exact done
#print axioms many_short_cover
end AlternatingRake

-- PrefixPairPart
namespace AlternatingRake

/-- Index along the tip-to-tip path across a unit gap. -/
def shortPairVertex (h i : Nat) : Pt :=
  if i ≤ h then (1,h-i) else (2,i-(h+1))

theorem short_pair_dist (h i j : Nat) :
    dist (shortPairVertex h i) (shortPairVertex h j) = ad i j := by
  by_cases a : i ≤ h <;> by_cases b : j ≤ h <;>
    simp [shortPairVertex, a, b, dist, ad] <;> omega

/-- A reflected pair of radii covers the entire diameter. -/
theorem short_pair_diameter (h a b : Nat) (sum : a+b=h) :
    Covers (fun v => ∃ i ≤ 2*h+1, v = shortPairVertex h i)
      [(shortPairVertex h a,a),(shortPairVertex h (2*a+1+b),b)] := by
  rintro v ⟨i,hi,rfl⟩
  by_cases low : i ≤ 2*a
  · exact ⟨(shortPairVertex h a,a), by simp, by
      change dist (shortPairVertex h a) (shortPairVertex h i) ≤ a
      rw [short_pair_dist]
      unfold ad
      omega⟩
  · exact ⟨(shortPairVertex h (2*a+1+b),b), by simp, by
      change dist (shortPairVertex h (2*a+1+b)) (shortPairVertex h i) ≤ b
      rw [short_pair_dist]
      unfold ad
      omega⟩

/-- The larger tile also reaches the left and right divider when its left end
is far enough from the two gate indices. It reaches a second right vertex
under the stronger condition. -/
theorem short_pair_dividers (h a b : Nat) (sum : a+b=h)
    (good : 2*a+2 ≤ h) :
    let c := shortPairVertex h (2*a+1+b)
    dist c (0,0) ≤ b ∧ dist c (3,0) ≤ b ∧
      (2*a+3 ≤ h → dist c (4,0) ≤ b) := by
  have side : ¬ (2*a+1+b ≤ h) := by omega
  simp [shortPairVertex, side, dist, ad]
  omega

/-- Cutting at the middle prefix preserves the smaller square budget. -/
theorem reflected_prefix_budget (phase : Bool) (h k j rest : Nat)
    (hk : j ≤ k) (eq : j+h+1=2*k)
    (total : rakeOrder phase h (j+rest) ≤ k*k) :
    rakeOrder (phaseAfter phase j) h rest ≤ (k-j)*(k-j) := by
  apply order_split_budget phase h j rest ((k-j)*(k-j)) (k*k) total
  have hs : 2*k-j = h+1 := by omega
  have split : k = j+(k-j) := by omega
  have hsum : 2*k-j = j+2*(k-j) := by omega
  have id : (j+(k-j))*(j+(k-j)) = (k-j)*(k-j)+j*(j+2*(k-j)) := by
    simp [Nat.mul_add, Nat.add_mul, Nat.two_mul]
    ac_rfl
  calc
    k*k = (j+(k-j))*(j+(k-j)) := congrArg (fun n : Nat => n*n) split
    _ = (k-j)*(k-j)+j*(j+2*(k-j)) := id
    _ = (k-j)*(k-j)+j*(h+1) := by rw [← hsum, hs]
    _ ≤ (k-j)*(k-j)+j*(h+1) := Nat.le_refl _

#print axioms short_pair_diameter
#print axioms short_pair_dividers
#print axioms reflected_prefix_budget

theorem reflected_prefix_reduce (phase : Bool) (h k j rest : Nat)
    (hk : j ≤ k) (eq : j+h+1=2*k)
    (total : rakeOrder phase h (j+rest) ≤ k*k)
    (front : Balls)
    (covered : Covers
      (fun v => RakePoint (IsGate phase) (gateAt phase (j+rest)) h v ∧
        v.1 < gateAt phase j) front)
    (distinct : (front.map Prod.snd).Nodup)
    (radii : ∀ r ∈ front.map Prod.snd, k-j ≤ r ∧ r < k)
    (ih : rakeOrder (phaseAfter phase j) h rest ≤ (k-j)*(k-j) →
      HasCover (phaseAfter phase j) h rest (k-j)) :
    HasCover phase h (j+rest) k := by
  obtain ⟨back, cov, nd, small⟩ :=
    ih (reflected_prefix_budget phase h k j rest hk eq total)
  have translate := gateAt_translate phase j rest
  have diff : gateAt phase (j+rest)-gateAt phase j =
      gateAt (phaseAfter phase j) rest := by omega
  refine ⟨front ++ shiftBalls (gateAt phase j) back,
    covers_alternating_from_split phase j _ h (by omega) front back covered (by rwa [diff]),
    ?_, ?_⟩
  · simpa only [List.map_append, shift_radii] using
      radius_nodup_join _ _ (k-j) distinct nd (fun r mem => (radii r mem).1) small
  · intro r mem
    simp only [List.map_append, shift_radii, List.mem_append] at mem
    rcases mem with hm | hm
    · exact (radii r hm).2
    · have := small r hm
      omega

#print axioms reflected_prefix_reduce
end AlternatingRake

-- PrefixProjectPart
namespace AlternatingRake

/-- Retraction of ambient coordinates onto the rake: clamp to the
finite spine and shorten teeth, discarding depth at nongates. -/
noncomputable def onRake (phase : Bool) (last h : Nat) (c : Pt) : Pt := by
  classical
  exact
    let q := project last h c
    if IsGate phase q.1 then q else (q.1,0)

theorem onRake_mem (phase : Bool) (last h : Nat) (c : Pt) :
    RakePoint (IsGate phase) last h (onRake phase last h c) := by
  rcases c with ⟨x,d⟩
  by_cases far : last < x
  · by_cases g : IsGate phase last <;> simp [onRake, project, far, RakePoint, g]
  · have hx : x ≤ last := by omega
    by_cases gate : IsGate phase x <;>
      simp [onRake, project, far, RakePoint, hx, gate, Nat.min_le_right]

theorem onRake_dist (phase : Bool) (last h : Nat) (c v : Pt)
    (hv : RakePoint (IsGate phase) last h v) :
    dist (onRake phase last h c) v ≤ dist c v := by
  have first := dist_project last h c v hv.1 hv.2.1
  apply Nat.le_trans _ first
  simp only [onRake]
  split
  · exact Nat.le_refl _
  · rename_i ng
    generalize he : project last h c = q at ng ⊢
    rcases q with ⟨x,d⟩
    rcases v with ⟨y,e⟩
    by_cases eq : x = y
    · have hz : e = 0 := hv.2.2.resolve_right (by simpa [eq] using ng)
      simp [dist, eq, hz, ad]
    · simp [dist, eq]

theorem hasCover_with_centers (p : Bool) (h t k : Nat) (has : HasCover p h t k) :
    ∃ bs : Balls, Covers (RakePoint (IsGate p) (gateAt p t) h) bs ∧
      (bs.map Prod.snd).Nodup ∧ (∀ r ∈ bs.map Prod.snd, r < k) ∧
      ∀ e ∈ bs, RakePoint (IsGate p) (gateAt p t) h e.1 := by
  obtain ⟨balls, cov, nd, rad⟩ := has
  let f : Pt × Nat → Pt × Nat := fun e => (onRake p (gateAt p t) h e.1, e.2)
  have radii : (balls.map f).map Prod.snd = balls.map Prod.snd := by
    rw [List.map_map]
    rfl
  refine ⟨balls.map f, ?_, by rwa [radii], by rwa [radii], ?_⟩
  · intro v hv
    obtain ⟨e, hm, near⟩ := cov v hv
    exact ⟨f e, List.mem_map.mpr ⟨e,hm,rfl⟩,
      Nat.le_trans (onRake_dist p _ _ e.1 v hv) near⟩
  · intro e mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    exact onRake_mem p _ _ b.1

/-- A cover from a taller, longer template restricts to a smaller rake. -/
theorem hasCover_of_template (p : Bool) (h H t T k : Nat)
    (ht : h ≤ H) (tt : t ≤ T) (has : HasCover p H T k) :
    HasCover p h t k := by
  have span := gateAt_translate p t (T-t)
  rw [Nat.add_sub_of_le tt] at span
  obtain ⟨balls, cov, nd, rad⟩ := has
  refine ⟨balls, ?_, nd, rad⟩
  intro v hv
  exact cov v ⟨by have := hv.1; omega, Nat.le_trans hv.2.1 ht, hv.2.2⟩

#print axioms hasCover_with_centers
#print axioms hasCover_of_template
end AlternatingRake

-- PrefixRadii
namespace AlternatingRake

def lowerRadius (k t i : Nat) : Nat := k-t+i
def upperRadius (k i : Nat) : Nat := k-1-i
def middleRadius (k t : Nat) : Nat := k-t+t/2

theorem reflected_radius_pair (h k t i : Nat)
    (fit : t ≤ k) (eq : t+h+1=2*k) (hi : i < t/2) :
    let a := lowerRadius k t i
    let b := upperRadius k i
    k-t ≤ a ∧ a < b ∧ b < k ∧ a+b=h := by
  simp only [lowerRadius, upperRadius]
  omega

theorem reflected_radius_index_injective (k t i j : Nat)
    (fit : t ≤ k) (hi : i < t/2) (hj : j < t/2) :
    (lowerRadius k t i = lowerRadius k t j ↔ i=j) ∧
    (upperRadius k i = upperRadius k j ↔ i=j) ∧
    lowerRadius k t i < upperRadius k j := by
  simp only [lowerRadius, upperRadius]
  omega

theorem reflected_radius_partition (k t r : Nat)
    (fit : t ≤ k) (low : k-t ≤ r) (high : r < k) :
    (∃ i < t/2, r = lowerRadius k t i) ∨
    (∃ i < t/2, r = upperRadius k i) ∨
    (t%2=1 ∧ r=middleRadius k t) := by
  by_cases a : r < k-t+t/2
  · exact Or.inl ⟨r-(k-t), by omega, by unfold lowerRadius; omega⟩
  · by_cases b : k-t+t/2+t%2 ≤ r
    · exact Or.inr (Or.inl ⟨k-1-r, by omega, by unfold upperRadius; omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by unfold middleRadius; omega⟩)

theorem reflected_middle (h k t i : Nat)
    (fit : t ≤ k) (eq : t+h+1=2*k) (odd : t%2=1) (hi : i < t/2) :
    lowerRadius k t i < middleRadius k t ∧
      middleRadius k t < upperRadius k i ∧ 2*middleRadius k t = h ∧
      2*lowerRadius k t i+2 ≤ h := by
  simp only [lowerRadius, upperRadius, middleRadius]
  omega

theorem reflected_odd_center (h k t : Nat)
    (fit : t ≤ k) (eq : t+h+1=2*k) (even : t%2=0) (large : 4 ≤ t) :
    2*lowerRadius k t (t/2-1)+1=h ∧
      2*lowerRadius k t (t/2-2)+3=h := by
  simp only [lowerRadius]
  omega

#print axioms reflected_radius_pair
#print axioms reflected_radius_index_injective
#print axioms reflected_radius_partition
#print axioms reflected_middle
#print axioms reflected_odd_center
end AlternatingRake

-- PrefixTilesPart
namespace AlternatingRake

def prefixPair (h a b : Nat) : Balls :=
  [(shortPairVertex h a,a),(shortPairVertex h (2*a+1+b),b)]

/-- The translated pair tile covers each tooth and the required extras.
The central odd-height pair can be used with no extras. -/
theorem prefix_pair_tile (s h a b : Nat) (hsum : a+b=h) :
    Covers (fun v =>
      (∃ d ≤ h, v = (s+1,d) ∨ v = (s+2,d)) ∨
      (2*a+2 ≤ h ∧ (v = (s,0) ∨ v = (s+3,0))) ∨
      (2*a+3 ≤ h ∧ v = (s+4,0)))
      (shiftBalls s (prefixPair h a b)) := by
  have transport : ∀ u, (∃ e ∈ prefixPair h a b, dist e.1 u ≤ e.2) →
      ∃ e ∈ shiftBalls s (prefixPair h a b), dist e.1 (shift s u) ≤ e.2 := by
    rintro u ⟨e, he, reach⟩
    exact ⟨(shift s e.1,e.2), List.mem_map.mpr ⟨e,he,rfl⟩, by
      simpa only [dist_shift] using reach⟩
  have path (d : Nat) (hd : d ≤ h) :
      (∃ e ∈ prefixPair h a b, dist e.1 (1,d) ≤ e.2) ∧
      (∃ e ∈ prefixPair h a b, dist e.1 (2,d) ≤ e.2) := by
    have first : shortPairVertex h (h-d) = (1,d) := by
      simp [shortPairVertex, Nat.sub_le]
      omega
    have right : ¬ h+1+d ≤ h := by omega
    have second : shortPairVertex h (h+1+d) = (2,d) := by
      simp [shortPairVertex, right]
      omega
    constructor
    · exact short_pair_diameter h a b hsum _ ⟨h-d, by omega, first.symm⟩
    · exact short_pair_diameter h a b hsum _ ⟨h+1+d, by omega, second.symm⟩
  have useBig (u : Pt) (reach : dist (shortPairVertex h (2*a+1+b)) u ≤ b) :=
    transport u ⟨(shortPairVertex h (2*a+1+b),b), by simp [prefixPair], reach⟩
  rintro v (⟨d,hd,rfl | rfl⟩ | ⟨good,rfl | rfl⟩ | ⟨great,rfl⟩)
  · simpa [shift, Nat.add_comm] using transport (1,d) (path d hd).1
  · simpa [shift, Nat.add_comm] using transport (2,d) (path d hd).2
  · simpa [shift] using useBig (0,0) (short_pair_dividers h a b hsum good).1
  · simpa [shift, Nat.add_comm] using useBig (3,0) (short_pair_dividers h a b hsum good).2.1
  · simpa [shift, Nat.add_comm] using
      useBig (4,0) ((short_pair_dividers h a b hsum (by omega)).2.2 great)

/-- The singleton tiles used at the ends, including the first divider in
the odd-height long-first case. -/
theorem prefix_single_tile (x h r : Nat) :
    Covers (fun v => (∃ d ≤ h, h ≤ 2*r+d ∧ v = (x,d)) ∨
      (h+1 ≤ 2*r ∧ v = (x+1,0))) [((x,h-r),r)] := by
  rintro v (⟨d,hd,low,rfl⟩ | ⟨right,rfl⟩)
  · exact ⟨((x,h-r),r), by simp, by simp [dist, ad]; omega⟩
  · have ne : x ≠ x+1 := by omega
    exact ⟨((x,h-r),r), by simp, by simp [dist, ad, ne]; omega⟩

#print axioms prefix_pair_tile
#print axioms prefix_single_tile
end AlternatingRake

-- PrefixEvenLongPart
namespace AlternatingRake

/-- Index the centers by radius, so distinctness follows from the list range. -/
def evenLongCenter (h k t r : Nat) : Pt :=
  if r < middleRadius k t then
    let i := r-(k-t)
    shift (3*i+1) (shortPairVertex h r)
  else if middleRadius k t < r then
    let i := k-1-r
    shift (3*i+1) (shortPairVertex h (2*lowerRadius k t i+1+r))
  else (0,h-r)

def evenLongBalls (h k t : Nat) : Balls :=
  (List.range' (k-t) t).map (fun r => (evenLongCenter h k t r,r))

theorem even_long_radii (h k t : Nat) :
    (evenLongBalls h k t).map Prod.snd = List.range' (k-t) t := by
  simp [evenLongBalls, Function.comp_def]

theorem even_long_prefix (h k t : Nat) (fit : t ≤ k)
    (eq : t+h+1 = 2*k) (odd : t%2=1) (large : 3 ≤ t) :
    Covers (fun v => v.1 < gateAt true t ∧ v.2 ≤ h ∧
      (v.2 = 0 ∨ IsGate true v.1)) (evenLongBalls h k t) := by
  have ball (r : Nat) (lo : k-t ≤ r) (hi : r < k) :
      (evenLongCenter h k t r,r) ∈ evenLongBalls h k t :=
    List.mem_map.mpr ⟨r, List.mem_range'_1.mpr ⟨lo,by omega⟩, rfl⟩
  have tiles (i : Nat) (hi : i < t/2) :
      ∀ e ∈ shiftBalls (3*i+1) (prefixPair h (lowerRadius k t i) (upperRadius k i)),
        e ∈ evenLongBalls h k t := by
    obtain ⟨lo,ab,bk,_⟩ := reflected_radius_pair h k t i fit eq hi
    obtain ⟨am,mb,_,_⟩ := reflected_middle h k t i fit eq odd hi
    intro e he
    simp only [shiftBalls,prefixPair,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,
      or_false] at he
    rcases he with rfl | rfl
    · have idx : lowerRadius k t i-(k-t)=i := by unfold lowerRadius; omega
      have be := ball (lowerRadius k t i) lo (by omega)
      simpa only [evenLongCenter, if_pos am, idx] using be
    · have idx : k-1-upperRadius k i=i := by unfold upperRadius; omega
      have notLow : ¬ upperRadius k i < middleRadius k t := by omega
      have be := ball (upperRadius k i) (by omega) bk
      simpa only [evenLongCenter, if_neg notLow, if_pos mb, idx] using be
  have paired (i : Nat) (hi : i < t/2) (v : Pt)
      (hv : (∃ d ≤ h, v = (3*i+1+1,d) ∨ v = (3*i+1+2,d)) ∨
        (v = (3*i+1,0) ∨ v = (3*i+1+3,0))) :
        ∃ e ∈ evenLongBalls h k t, dist e.1 v ≤ e.2 := by
    obtain ⟨_,_,_,sum⟩ := reflected_radius_pair h k t i fit eq hi
    obtain ⟨_,_,_,good⟩ := reflected_middle h k t i fit eq odd hi
    have cover := prefix_pair_tile (3*i+1) h _ _ sum
    have valid : (∃ d ≤ h, v = (3*i+1+1,d) ∨ v = (3*i+1+2,d)) ∨
        (2*lowerRadius k t i+2 ≤ h ∧ (v = (3*i+1,0) ∨ v = (3*i+1+3,0))) ∨
        (2*lowerRadius k t i+3 ≤ h ∧ v = (3*i+1+4,0)) := by
      rcases hv with hp | hv
      · exact Or.inl hp
      · exact Or.inr (Or.inl ⟨good,hv⟩)
    obtain ⟨e,mem,reach⟩ := cover v valid
    exact ⟨e,tiles i hi e mem,reach⟩
  rintro ⟨x,d⟩ ⟨hx,hd,gate⟩
  change x < gateAt true t at hx
  change d ≤ h at hd
  change d=0 ∨ IsGate true x at gate
  simp [gateAt,gapStart,odd] at hx
  by_cases zero : x=0
  · subst x
    have twice : 2*middleRadius k t=h := by unfold middleRadius; omega
    have be := ball (middleRadius k t) (by unfold middleRadius; omega)
      (by unfold middleRadius; omega)
    have belong : ((0,h-middleRadius k t),middleRadius k t) ∈ evenLongBalls h k t := by
      simpa [evenLongCenter] using be
    obtain ⟨e,mem,reach⟩ := prefix_single_tile 0 h (middleRadius k t) (0,d)
      (Or.inl ⟨d,hd,by omega,rfl⟩)
    simp only [List.mem_singleton] at mem
    exact ⟨e,mem.symm ▸ belong,reach⟩
  · by_cases rem0 : x%3=0
    · have i : x/3-1 < t/2 := by omega
      exact paired (x/3-1) i (x,d) (Or.inl ⟨d,hd,Or.inr (by
        congr 1 <;> omega)⟩)
    · by_cases rem2 : x%3=2
      · have i : x/3 < t/2 := by omega
        exact paired (x/3) i (x,d) (Or.inl ⟨d,hd,Or.inl (by
          congr 1 <;> omega)⟩)
      · have dz : d=0 := by
          rcases gate with z | g
          · exact z
          · simp [IsGate,gapStart,rem0,rem2] at g
        subst d
        by_cases last : x/3=t/2
        · have i : t/2-1 < t/2 := by omega
          exact paired (t/2-1) i (x,0) (Or.inr (Or.inr (by
            congr 1 <;> omega)))
        · have i : x/3 < t/2 := by omega
          exact paired (x/3) i (x,0) (Or.inr (Or.inl (by
            congr 1 <;> omega)))

/-- Whole middle-band reduction for even height, starting with a long gap. -/
theorem even_long_middle (h k t rest : Nat) (fit : t ≤ k)
    (eq : t+h+1=2*k) (odd : t%2=1) (large : 3≤t)
    (total : rakeOrder true h (t+rest) ≤ k*k)
    (ih : rakeOrder (phaseAfter true t) h rest ≤ (k-t)*(k-t) →
      HasCover (phaseAfter true t) h rest (k-t)) :
    HasCover true h (t+rest) k := by
  apply reflected_prefix_reduce true h k t rest fit eq total (evenLongBalls h k t) ?_ ?_ ?_ ih
  · rintro v ⟨⟨_,hd,hv⟩,hx⟩
    exact even_long_prefix h k t fit eq odd large v ⟨hx,hd,hv⟩
  · rw [even_long_radii]
    exact List.nodup_range'
  · intro r mem
    rw [even_long_radii,List.mem_range'_1] at mem
    omega

#print axioms even_long_prefix
#print axioms even_long_middle
end AlternatingRake

-- PrefixEvenShortPart
namespace AlternatingRake

def flipSpine (last : Nat) (v : Pt) : Pt := (last-v.1,v.2)

theorem flip_spine_dist (last : Nat) (u v : Pt) (hu : u.1 ≤ last)
    (hv : v.1 ≤ last) : dist (flipSpine last u) (flipSpine last v)=dist u v := by
  rcases u with ⟨x,d⟩
  rcases v with ⟨y,e⟩
  simp only at hu hv
  by_cases same : x=y
  · simp [dist,flipSpine,same]
  · have diff : last-x ≠ last-y := by omega
    simp [dist,flipSpine,same,diff,ad]
    omega

def evenShortBalls (h k t : Nat) : Balls :=
  let last := 3*(t/2)
  (evenLongBalls h k t).map (fun e => (flipSpine last (project last h e.1),e.2))

theorem even_short_radii (h k t : Nat) :
    (evenShortBalls h k t).map Prod.snd = List.range' (k-t) t := by
  simpa only [evenShortBalls, List.map_map] using even_long_radii h k t

theorem even_short_prefix (h k t : Nat) (fit : t≤k)
    (eq : t+h+1=2*k) (odd : t%2=1) (large : 3≤t) :
    Covers (fun v => v.1 < gateAt false t ∧ v.2≤h ∧
      (v.2=0 ∨ IsGate false v.1)) (evenShortBalls h k t) := by
  intro v ⟨hx,hd,g⟩
  let last := 3*(t/2)
  let w := flipSpine last v
  have vx : v.1≤last := by
    simp [gateAt,gapStart,odd] at hx
    dsimp [last]
    omega
  have wx : w.1≤last := Nat.sub_le ..
  have wg : w.2=0 ∨ IsGate true w.1 := by
    rcases g with z | q
    · exact Or.inl z
    · apply Or.inr
      simp [w,flipSpine,last,IsGate,gapStart] at q ⊢
      omega
  have wb : w.1 < gateAt true t := by
    simp [gateAt,gapStart,odd]
    exact Nat.lt_of_le_of_lt wx (by dsimp [last]; omega)
  obtain ⟨e,mem,dist₀⟩ := even_long_prefix h k t fit eq odd large w ⟨wb,hd,wg⟩
  let c := project last h e.1
  have cx : c.1 ≤ last := by
    dsimp [c,project]
    split <;> simp_all
  have back : flipSpine last w=v := by
    apply Prod.ext
    · change last-(last-v.1)=v.1
      omega
    · rfl
  refine ⟨(flipSpine last c,e.2), List.mem_map.mpr ⟨e,mem,rfl⟩, ?_⟩
  have he := flip_spine_dist last c w cx wx
  rw [back] at he
  change dist (flipSpine last c) v ≤ e.2
  rw [he]
  exact Nat.le_trans (dist_project last h e.1 w wx hd) dist₀

theorem even_short_middle (h k t rest : Nat) (fit : t≤k)
    (eq : t+h+1=2*k) (odd : t%2=1) (large : 3≤t)
    (total : rakeOrder false h (t+rest) ≤ k*k)
    (ih : rakeOrder (phaseAfter false t) h rest ≤ (k-t)*(k-t) →
      HasCover (phaseAfter false t) h rest (k-t)) :
    HasCover false h (t+rest) k := by
  apply reflected_prefix_reduce false h k t rest fit eq total (evenShortBalls h k t) ?_ ?_ ?_ ih
  · rintro v ⟨⟨_,hd,hv⟩,hx⟩
    exact even_short_prefix h k t fit eq odd large v ⟨hx,hd,hv⟩
  · rw [even_short_radii]
    exact List.nodup_range'
  · intro r mem
    rw [even_short_radii,List.mem_range'_1] at mem
    omega

#print axioms even_short_prefix
#print axioms even_short_middle
end AlternatingRake

-- PrefixOddShortPart
namespace AlternatingRake

def oddShortBlock (m i : Nat) : Nat :=
  if i=m-1 then 0 else if i=m-2 then 1 else i+2

def oddShortIndex (m j : Nat) : Nat :=
  if j=0 then m-1 else if j=1 then m-2 else j-2

theorem odd_short_block_index (m j : Nat) (large : 2≤m) (hj : j<m) :
    oddShortIndex m j<m ∧ oddShortBlock m (oddShortIndex m j)=j ∧
      (j>0 → oddShortIndex m j + 2≤m) := by
  by_cases zero : j=0
  · subst j
    simp [oddShortIndex,oddShortBlock]
    omega
  · by_cases one : j=1
    · subst j
      have diff : m-2 ≠ m-1 := by omega
      simp [oddShortIndex,oddShortBlock,diff]
      omega
    · have neq1 : j-2 ≠ m-1 := by omega
      have neq2 : j-2 ≠ m-2 := by omega
      simp [oddShortIndex,oddShortBlock,zero,one,neq1,neq2]
      omega

def oddShortShiftedCenter (h k t r : Nat) : Pt :=
  if r < middleRadius k t then
    let i := r-(k-t)
    shift (3*oddShortBlock (t/2) i) (shortPairVertex h r)
  else
    let i := k-1-r
    shift (3*oddShortBlock (t/2) i) (shortPairVertex h (2*lowerRadius k t i+1+r))

def oddShortShiftedBalls (h k t : Nat) : Balls :=
  (List.range' (k-t) t).map (fun r => (oddShortShiftedCenter h k t r,r))

theorem odd_short_shifted_cover (h k t : Nat) (fit : t≤k)
    (eq : t+h+1=2*k) (even : t%2=0) (large : 4≤t) :
    Covers (fun w => 1≤w.1 ∧ w.1≤3*(t/2) ∧ w.2≤h ∧
      (w.1%3=0 → w.2=0)) (oddShortShiftedBalls h k t) := by
  have ball (r : Nat) (lo : k-t≤r) (hi : r<k) :
      (oddShortShiftedCenter h k t r,r) ∈ oddShortShiftedBalls h k t :=
    List.mem_map.mpr ⟨r,List.mem_range'_1.mpr ⟨lo,by omega⟩,rfl⟩
  have useTile (j : Nat) (hj : j<t/2) (v : Pt)
      (hv : (∃ d≤h, v=(3*j+1,d) ∨ v=(3*j+2,d)) ∨
        (j>0 ∧ (v=(3*j,0) ∨ v=(3*j+3,0)))) :
        ∃ e ∈ oddShortShiftedBalls h k t, dist e.1 v≤e.2 := by
    let i := oddShortIndex (t/2) j
    obtain ⟨hi,block,goodIndex⟩ := odd_short_block_index (t/2) j (by omega) hj
    change i<t/2 at hi
    change oddShortBlock (t/2) i=j at block
    change j>0 → i+2≤t/2 at goodIndex
    let a := lowerRadius k t i
    let b := upperRadius k i
    obtain ⟨lo,ab,bk,hsum⟩ := reflected_radius_pair h k t i fit eq hi
    change k-t≤a at lo
    change a<b at ab
    change b<k at bk
    change a+b=h at hsum
    have before : a<middleRadius k t := by
      simp [a,lowerRadius,middleRadius]
      omega
    have after : ¬ b<middleRadius k t := by
      simp [b,upperRadius,middleRadius]
      omega
    have belongs : ∀ e ∈ shiftBalls (3*j) (prefixPair h a b),
        e ∈ oddShortShiftedBalls h k t := by
      intro e he
      simp only [shiftBalls,prefixPair,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,
        or_false] at he
      rcases he with rfl | rfl
      · have idx : a-(k-t)=i := by simp [a,lowerRadius]; omega
        simpa only [oddShortShiftedCenter,if_pos before,idx,block] using ball a lo (by omega)
      · have idx : k-1-b=i := by simp [b,upperRadius]; omega
        simpa only [oddShortShiftedCenter,if_neg after,idx,block] using ball b (by omega) bk
    have cover := prefix_pair_tile (3*j) h a b hsum
    have valid : (∃ d≤h, v=(3*j+1,d) ∨ v=(3*j+2,d)) ∨
        (2*a+2≤h ∧ (v=(3*j,0) ∨ v=(3*j+3,0))) ∨
        (2*a+3≤h ∧ v=(3*j+4,0)) := by
      rcases hv with hp | ⟨jp, extras⟩
      · exact Or.inl hp
      · have ii := goodIndex jp
        have g : 2*a+2≤h := by simp [a,lowerRadius]; omega
        exact Or.inr (Or.inl ⟨g,extras⟩)
    obtain ⟨e,me,near⟩ := cover v valid
    exact ⟨e,belongs e me,near⟩
  rintro ⟨x,d⟩ ⟨left,right,hd,hd0⟩
  change 1≤x at left
  change x≤3*(t/2) at right
  change d≤h at hd
  change x%3=0 → d=0 at hd0
  by_cases rem1 : x%3=1
  · exact useTile (x/3) (by omega) (x,d) (Or.inl ⟨d,hd,Or.inl (by congr 1 <;> omega)⟩)
  · by_cases rem2 : x%3=2
    · exact useTile (x/3) (by omega) (x,d) (Or.inl ⟨d,hd,Or.inr (by congr 1 <;> omega)⟩)
    · have dz := hd0 (by omega)
      subst d
      by_cases first : x=3
      · exact useTile 1 (by omega) (x,0) (Or.inr ⟨by omega, Or.inl (by simp [first])⟩)
      · exact useTile (x/3-1) (by omega) (x,0) (Or.inr ⟨by omega, Or.inr (by
          congr 1 <;> omega)⟩)

def dropSpineOne (u : Pt) : Pt := (u.1-1,u.2)

theorem drop_spine_one_dist (u v : Pt) :
    dist (dropSpineOne u) v ≤ dist u (shift 1 v) := by
  rcases u with ⟨x,d⟩
  rcases v with ⟨y,e⟩
  by_cases eq : x=y+1
  · subst x
    simp [dist,shift,dropSpineOne]
  · by_cases same : x-1=y <;>
      simp [dist,shift,dropSpineOne,ad,eq,same] <;> omega

def oddShortBalls (h k t : Nat) : Balls :=
  (oddShortShiftedBalls h k t).map (fun e => (dropSpineOne e.1,e.2))

theorem odd_short_radii (h k t : Nat) :
    (oddShortBalls h k t).map Prod.snd = List.range' (k-t) t := by
  simp [oddShortBalls,oddShortShiftedBalls,Function.comp_def]

theorem odd_short_prefix (h k t : Nat) (fit : t≤k)
    (eq : t+h+1=2*k) (even : t%2=0) (large : 4≤t) :
    Covers (fun v => v.1 < gateAt false t ∧ v.2≤h ∧
      (v.2=0 ∨ IsGate false v.1)) (oddShortBalls h k t) := by
  intro v ⟨hx,hd,g⟩
  have bound : (shift 1 v).1≤3*(t/2) := by
    simp [gateAt,gapStart,even] at hx
    simp [shift]
    omega
  have depth : (shift 1 v).1%3=0 → (shift 1 v).2=0 := by
    intro rem
    rcases g with dz | gate
    · exact dz
    · simp [shift] at rem
      simp [IsGate,gapStart] at gate
      omega
  obtain ⟨e,me,near⟩ := odd_short_shifted_cover h k t fit eq even large (shift 1 v)
    ⟨by simp [shift],bound,hd,depth⟩
  exact ⟨(dropSpineOne e.1,e.2), List.mem_map.mpr ⟨e,me,rfl⟩,
    Nat.le_trans (drop_spine_one_dist e.1 v) near⟩

theorem odd_short_middle (h k t rest : Nat) (fit : t≤k)
    (eq : t+h+1=2*k) (even : t%2=0) (large : 4≤t)
    (total : rakeOrder false h (t+rest) ≤ k*k)
    (ih : rakeOrder (phaseAfter false t) h rest ≤ (k-t)*(k-t) →
      HasCover (phaseAfter false t) h rest (k-t)) :
    HasCover false h (t+rest) k := by
  apply reflected_prefix_reduce false h k t rest fit eq total (oddShortBalls h k t) ?_ ?_ ?_ ih
  · rintro v ⟨⟨_,hd,hv⟩,hx⟩
    exact odd_short_prefix h k t fit eq even large v ⟨hx,hd,hv⟩
  · rw [odd_short_radii]
    exact List.nodup_range'
  · intro r mem
    rw [odd_short_radii,List.mem_range'_1] at mem
    omega

#print axioms odd_short_prefix
#print axioms odd_short_middle
end AlternatingRake

-- PrefixOddLongPart
namespace AlternatingRake

def oddLongCenter (h k t r : Nat) : Pt :=
  if r=middleRadius k t then (0,h-r)
  else if r=middleRadius k t-1 then (3*(t/2)-1,h-r)
  else evenLongCenter h k t r

def oddLongBalls (h k t : Nat) : Balls :=
  (List.range' (k-t) t).map (fun r => (oddLongCenter h k t r,r))

theorem odd_long_radii (h k t : Nat) :
    (oddLongBalls h k t).map Prod.snd = List.range' (k-t) t := by
  simp [oddLongBalls, Function.comp_def]

theorem odd_long_prefix (h k t : Nat) (fit : t≤k) (eq : t+h+1=2*k)
    (even : t%2=0) (large : 4≤t) :
    Covers (fun v => v.1 < gateAt true t ∧ v.2≤h ∧
      (v.2=0 ∨ IsGate true v.1)) (oddLongBalls h k t) := by
  let mid := middleRadius k t
  let finalGate := 3*(t/2)-1
  have midEq : 2*mid=h+1 := by simp [mid,middleRadius]; omega
  have midPos : 0<mid := by omega
  have ball (r : Nat) (lo : k-t≤r) (hi : r<k) :
      (oddLongCenter h k t r,r) ∈ oddLongBalls h k t :=
    List.mem_map.mpr ⟨r,List.mem_range'_1.mpr ⟨lo,by omega⟩,rfl⟩
  have firstBall : ((0,h-mid),mid) ∈ oddLongBalls h k t := by
    have be := ball mid (by simp [mid,middleRadius]) (by simp [mid,middleRadius]; omega)
    simpa [oddLongCenter,mid] using be
  have lastBall : ((finalGate,h-(mid-1)),mid-1) ∈ oddLongBalls h k t := by
    have notMid : mid-1 ≠ mid := by omega
    have be := ball (mid-1) (by simp [mid,middleRadius]; omega)
      (by simp [mid,middleRadius]; omega)
    simpa only [oddLongCenter, ← show mid = middleRadius k t from rfl,
      if_neg notMid, if_pos rfl, finalGate] using be
  have useSingle (x r : Nat) (mem : ((x,h-r),r) ∈ oddLongBalls h k t)
      (v : Pt) (hv : (∃ d≤h, h≤2*r+d ∧ v=(x,d)) ∨
        (h+1≤2*r ∧ v=(x+1,0))) :
        ∃ e ∈ oddLongBalls h k t, dist e.1 v≤e.2 := by
    obtain ⟨e,me,near⟩ := prefix_single_tile x h r v hv
    exact ⟨e,(List.mem_singleton.mp me).symm ▸ mem,near⟩
  have paired (i : Nat) (hi : i+1<t/2) (v : Pt)
      (hv : (∃ d≤h, v=(3*i+1+1,d) ∨ v=(3*i+1+2,d)) ∨
        (v=(3*i+1+3,0)) ∨
        (i+2=t/2 ∧ v=(3*i+1+4,0))) :
        ∃ e ∈ oddLongBalls h k t, dist e.1 v≤e.2 := by
    let a := lowerRadius k t i
    let b := upperRadius k i
    obtain ⟨lo,ab,bk,hsum⟩ := reflected_radius_pair h k t i fit eq (by omega)
    change k-t≤a at lo
    change a<b at ab
    change b<k at bk
    change a+b=h at hsum
    have low : a<mid-1 := by simp [a,mid,lowerRadius,middleRadius]; omega
    have high : mid<b := by simp [b,mid,upperRadius,middleRadius]; omega
    have belongs : ∀ e ∈ shiftBalls (3*i+1) (prefixPair h a b),
        e ∈ oddLongBalls h k t := by
      intro e me
      simp only [shiftBalls,prefixPair,List.map_cons,List.map_nil,List.mem_cons,List.mem_nil_iff,
        or_false] at me
      rcases me with rfl | rfl
      · have idx : a-(k-t)=i := by simp [a,lowerRadius]; omega
        have be := ball a lo (by omega)
        simp only [oddLongCenter, ← show mid = middleRadius k t from rfl,
          if_neg (show a≠mid by omega), if_neg (show a≠mid-1 by omega)] at be
        simpa only [evenLongCenter, if_pos (show a<middleRadius k t by omega), idx] using be
      · have idx : k-1-b=i := by simp [b,upperRadius]; omega
        have be := ball b (by omega) bk
        simp only [oddLongCenter, ← show mid = middleRadius k t from rfl,
          if_neg (show b≠mid by omega), if_neg (show b≠mid-1 by omega)] at be
        simpa only [evenLongCenter, if_neg (show ¬ b<middleRadius k t by omega),
          if_pos (show middleRadius k t<b by omega), idx] using be
    have good : 2*a+3≤h := by omega
    have valid : (∃ d≤h, v=(3*i+1+1,d) ∨ v=(3*i+1+2,d)) ∨
        (2*a+2≤h ∧ (v=(3*i+1,0) ∨ v=(3*i+1+3,0))) ∨
        (2*a+3≤h ∧ v=(3*i+1+4,0)) := by
      rcases hv with paths | divider | ⟨_,endGate⟩
      · exact Or.inl paths
      · exact Or.inr (Or.inl ⟨by omega,Or.inr divider⟩)
      · exact Or.inr (Or.inr ⟨good,endGate⟩)
    obtain ⟨e,me,reach⟩ := prefix_pair_tile (3*i+1) h a b hsum v valid
    exact ⟨e,belongs e me,reach⟩
  rintro ⟨x,d⟩ ⟨hx,hd,g⟩
  change x<gateAt true t at hx
  change d≤h at hd
  change d=0 ∨ IsGate true x at g
  simp [gateAt,gapStart,even] at hx
  have offGate (rem : x%3=1) : d=0 := by
    rcases g with z | gate
    · exact z
    · simp [IsGate,gapStart,rem] at gate
  by_cases zero : x=0
  · exact useSingle 0 mid firstBall _ (Or.inl ⟨d,hd,by omega,by simp [zero]⟩)
  · by_cases one : x=1
    · exact useSingle 0 mid firstBall _ (Or.inr ⟨by omega,by
        rw [one,offGate (by omega)]⟩)
    · by_cases last : x=finalGate
      · by_cases root : d=0
        · have i : t/2-2+1<t/2 := by omega
          exact paired (t/2-2) i _ (Or.inr (Or.inr ⟨by omega,by
            apply Prod.ext
            · dsimp [finalGate] at last
              change x=3*(t/2-2)+1+4
              omega
            · exact root⟩))
        · exact useSingle finalGate (mid-1) lastBall _ (Or.inl ⟨d,hd,by omega,by rw [last]⟩)
      · have bound : x+1<3*(t/2) := by dsimp [finalGate] at last; omega
        by_cases rem0 : x%3=0
        · exact paired (x/3-1) (by omega) _ (Or.inl ⟨d,hd,Or.inr (by congr 1 <;> omega)⟩)
        · by_cases rem2 : x%3=2
          · exact paired (x/3) (by omega) _ (Or.inl ⟨d,hd,Or.inl (by congr 1 <;> omega)⟩)
          · have dz := offGate (by omega)
            exact paired (x/3-1) (by omega) _ (Or.inr (Or.inl (by
              apply Prod.ext
              · change x=3*(x/3-1)+1+3
                omega
              · exact dz)))

theorem odd_long_middle (h k t rest : Nat) (fit : t≤k)
    (eq : t+h+1=2*k) (even : t%2=0) (large : 4≤t)
    (total : rakeOrder true h (t+rest) ≤ k*k)
    (ih : rakeOrder (phaseAfter true t) h rest ≤ (k-t)*(k-t) →
      HasCover (phaseAfter true t) h rest (k-t)) :
    HasCover true h (t+rest) k := by
  apply reflected_prefix_reduce true h k t rest fit eq total (oddLongBalls h k t) ?_ ?_ ?_ ih
  · rintro v ⟨⟨_,hd,hv⟩,hx⟩
    exact odd_long_prefix h k t fit eq even large v ⟨hx,hd,hv⟩
  · rw [odd_long_radii]
    exact List.nodup_range'
  · intro r mem
    rw [odd_long_radii,List.mem_range'_1] at mem
    omega

#print axioms odd_long_prefix
#print axioms odd_long_middle
end AlternatingRake

-- MiddleUnifiedPart
namespace AlternatingRake

/-- One prefix with exactly the requested radius interval, in either phase. -/
theorem middle_prefix_all (p : Bool) (h k t : Nat) (fit : t≤k)
    (eq : t+h+1=2*k) (large : 3≤t) :
    ∃ front : Balls,
      Covers (fun v => v.1 < gateAt p t ∧ v.2≤h ∧ (v.2=0 ∨ IsGate p v.1)) front ∧
      front.map Prod.snd = List.range' (k-t) t := by
  cases p
  · by_cases odd : t%2=1
    · exact ⟨_,even_short_prefix h k t fit eq odd large,even_short_radii h k t⟩
    · exact ⟨_,odd_short_prefix h k t fit eq (by omega) (by omega),odd_short_radii h k t⟩
  · by_cases odd : t%2=1
    · exact ⟨_,even_long_prefix h k t fit eq odd large,even_long_radii h k t⟩
    · exact ⟨_,odd_long_prefix h k t fit eq (by omega) (by omega),odd_long_radii h k t⟩

theorem gate_strict (p : Bool) (i j : Nat) (lt : i<j) : gateAt p i < gateAt p j := by
  have trans := gateAt_translate p i (j-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt)] at trans
  have pos : 0 < gateAt (phaseAfter p i) (j-i) := by
    generalize phaseAfter p i = q
    cases q <;> simp [gateAt,gapStart] <;> omega
  omega

/-- The entire middle band: use just a prefix when it is large enough to
contain the whole rake; otherwise recurse on the strict smaller budget. -/
theorem middle_band_cover (p : Bool) (h k t n : Nat) (fit : t≤k)
    (eq : t+h+1=2*k) (large : 3≤t) (total : rakeOrder p h n≤k*k)
    (ih : ∀ l<k, ∀ q m, rakeOrder q h m≤l*l → HasCover q h m l) :
    HasCover p h n k := by
  obtain ⟨front,covered,radii⟩ := middle_prefix_all p h k t fit eq large
  have distinct : (front.map Prod.snd).Nodup := by
    rw [radii]
    exact List.nodup_range'
  have band : ∀ r ∈ front.map Prod.snd, k-t≤r ∧ r<k := by
    intro r mem
    rw [radii,List.mem_range'_1] at mem
    omega
  by_cases cut : n<t
  · refine ⟨front,?_,distinct,fun r mem => (band r mem).2⟩
    intro v hv
    exact covered v ⟨Nat.lt_of_le_of_lt hv.1 (gate_strict p n t cut),hv.2⟩
  · let rest := n-t
    have he : t+rest=n := by dsimp [rest]; omega
    rw [← he] at total ⊢
    refine reflected_prefix_reduce p h k t rest fit eq total front ?_ distinct band ?_
    · rintro v ⟨hv,hx⟩
      exact covered v ⟨hx,hv.2⟩
    · exact ih (k-t) (by omega) _ _

#print axioms middle_band_cover
end AlternatingRake

-- LongTipPart
namespace AlternatingRake

/-- Two radii tile a contiguous segment of a tooth. -/
theorem long_tooth_pair (x low a b : Nat) :
    Covers (fun v => v.1=x ∧ low≤v.2 ∧ v.2<low+2*(a+b+1))
      [((x,low+a),a),((x,low+2*a+1+b),b)] := by
  rintro ⟨y,d⟩ ⟨same,lo,hi⟩
  change y=x at same
  change low≤d at lo
  change d<low+2*(a+b+1) at hi
  subst y
  by_cases early : d≤low+2*a
  · exact ⟨((x,low+a),a),by simp,by simp [dist,ad]; omega⟩
  · exact ⟨((x,low+2*a+1+b),b),by simp,by simp [dist,ad]; omega⟩

def longTipCenter (p : Bool) (low k j m r : Nat) : Pt :=
  if r<j+m then (gateAt p (r-j),low+r)
  else
    let i := k-1-r
    (gateAt p i,low+2*(j+i)+1+r)

def longTipBalls (p : Bool) (low k j m : Nat) : Balls :=
  ((List.range' (k-m) m ++ List.range' j m).map
    (fun r => (longTipCenter p low k j m r,r)))

theorem long_tip_radii (p : Bool) (low k j m : Nat) :
    (longTipBalls p low k j m).map Prod.snd = List.range' (k-m) m ++ List.range' j m := by
  simp [longTipBalls,Function.comp_def]

/-- Simultaneously tile the same-length tip segment of every tooth, using
two disjoint radius intervals. -/
theorem long_tips_covered (p : Bool) (low k j m : Nat) (room : j+2*m≤k) :
    Covers (fun v => ∃ i<m, v.1=gateAt p i ∧ low≤v.2 ∧ v.2<low+2*(k+j))
      (longTipBalls p low k j m) := by
  rintro v ⟨i,hi,hx,lo,top⟩
  have eq : j+i+(k-1-i)+1=k+j := by omega
  obtain ⟨e,mem,reach⟩ := long_tooth_pair (gateAt p i) low (j+i) (k-1-i) v
    ⟨hx,lo,by rwa [eq]⟩
  have ball (r : Nat) (mr : r ∈ List.range' (k-m) m ++ List.range' j m) :
      (longTipCenter p low k j m r,r) ∈ longTipBalls p low k j m :=
    List.mem_map.mpr ⟨r,mr,rfl⟩
  refine ⟨e,?_,reach⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  · have br := ball (j+i) (List.mem_append_right _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
    simpa [longTipCenter,show j+i<j+m by omega,Nat.add_sub_cancel_left] using br
  · have br := ball (k-1-i) (List.mem_append_left _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
    have idx : k-1-(k-1-i)=i := by omega
    simpa only [longTipCenter,if_neg (show ¬k-1-i<j+m by omega),idx] using br

theorem long_tip_distinct (p : Bool) (low k j m : Nat) (room : j+2*m≤k) :
    ((longTipBalls p low k j m).map Prod.snd).Nodup := by
  rw [long_tip_radii]
  apply radius_nodup_join _ _ (k-m) List.nodup_range' List.nodup_range'
  · intro r mem
    exact (List.mem_range'_1.mp mem).1
  · intro r mem
    have := (List.mem_range'_1.mp mem).2
    omega

#print axioms long_tips_covered
#print axioms long_tip_distinct
end AlternatingRake

-- LongReducePart
namespace AlternatingRake

theorem gate_has_index (p : Bool) (t x : Nat) (bound : x≤gateAt p t)
    (gate : IsGate p x) : ∃ i≤t, x=gateAt p i := by
  let i := 2*(x/3) + (if x%3=0 then 0 else 1)
  have atGate : x=gateAt p i := by
    cases p <;> by_cases rem : x%3=0 <;>
      simp [i, rem, IsGate, gateAt, gapStart] at gate ⊢ <;> omega
  refine ⟨i, ?_, atGate⟩
  by_cases good : i≤t
  · exact good
  have lt := gate_strict p t i (by omega)
  omega

theorem long_shorten_budget (p : Bool) (h₀ t k K : Nat)
    (split : k=K+2*(t+1))
    (total : rakeOrder p (h₀+2*(k+K)) t≤k*k) :
    rakeOrder p h₀ t≤K*K := by
  have eq : k*k = K*K+(t+1)*(2*(k+K)) := by
    rw [split]
    simp only [Nat.mul_add,Nat.add_mul,Nat.two_mul,Nat.mul_two]
    ac_rfl
  unfold rakeOrder at total ⊢
  rw [Nat.mul_add,eq] at total
  omega

/-- Removing equal tip segments uses exactly the largest radii, leaving
a smaller square-budget instance on the same spine. -/
theorem long_shorten_cover (p : Bool) (h₀ t k K : Nat)
    (split : k=K+2*(t+1))
    (total : rakeOrder p (h₀+2*(k+K)) t≤k*k)
    (ih : rakeOrder p h₀ t≤K*K → HasCover p h₀ t K) :
    HasCover p (h₀+2*(k+K)) t k := by
  obtain ⟨back, cov, nd, rad⟩ := ih (long_shorten_budget p h₀ t k K split total)
  let front := longTipBalls p (h₀+1) k K (t+1)
  have room : K+2*(t+1)≤k := by omega
  have frontBand : ∀ r ∈ front.map Prod.snd, K≤r ∧ r<k := by
    intro r mem
    change r ∈ (longTipBalls p (h₀+1) k K (t+1)).map Prod.snd at mem
    rw [long_tip_radii,List.mem_append] at mem
    rcases mem with high | low
    · have := List.mem_range'_1.mp high
      omega
    · have := List.mem_range'_1.mp low
      omega
  refine ⟨front++back,?_,?_,?_⟩
  · intro v hv
    by_cases small : v.2≤h₀
    · obtain ⟨e,mem,reach⟩ := cov v ⟨hv.1,small,hv.2.2⟩
      exact ⟨e,List.mem_append_right _ mem,reach⟩
    · have gate : IsGate p v.1 := hv.2.2.resolve_left (by omega)
      obtain ⟨i,hi,atGate⟩ := gate_has_index p t v.1 hv.1 gate
      have hd := hv.2.1
      obtain ⟨e,mem,reach⟩ := long_tips_covered p (h₀+1) k K (t+1) room v
        ⟨i,by omega,atGate,by omega,by omega⟩
      exact ⟨e,List.mem_append_left _ mem,reach⟩
  · rw [List.map_append]
    exact radius_nodup_join _ _ K (long_tip_distinct p _ k K _ room) nd
      (fun r mem => (frontBand r mem).1) rad
  · intro r mem
    rw [List.map_append,List.mem_append] at mem
    rcases mem with f | b
    · exact (frontBand r f).2
    · have := rad r b
      omega

#print axioms long_shorten_budget
#print axioms long_shorten_cover
end AlternatingRake

-- LongTerminalPart
namespace AlternatingRake

theorem long_terminal_cover (p : Bool) (h₀ t k j : Nat)
    (small : h₀≤1) (room : j+2*(t+1)<k) :
    HasCover p (h₀+2*(k+j)) t k := by
  let front := longTipBalls p (h₀+1) k j (t+1)
  let r := k-(t+1)-1
  let mid := gateAt p t/2
  have rhi : r<k := by dsimp [r]; omega
  have rlo : t+1≤r := by dsimp [r]; omega
  have bound : 2*(gateAt p t+1)≤3*(t+1) := (spine_bounds p t).1
  have radii (s : Nat) (mem : s ∈ front.map Prod.snd) : s<k ∧ s≠r := by
    change s ∈ (longTipBalls p (h₀+1) k j (t+1)).map Prod.snd at mem
    rw [long_tip_radii,List.mem_append] at mem
    rcases mem with a | b
    · have := List.mem_range'_1.mp a
      dsimp [r]
      omega
    · have := List.mem_range'_1.mp b
      dsimp [r]
      omega
  refine ⟨((mid,0),r)::front,?_,?_,?_⟩
  · intro v hv
    by_cases lo : v.2≤h₀
    · refine ⟨((mid,0),r),by simp,?_⟩
      rcases v with ⟨x,d⟩
      have hx := hv.1
      change x≤gateAt p t at hx
      change d≤h₀ at lo
      change dist (mid,0) (x,d)≤r
      by_cases near : mid=x <;> simp [dist,ad,near] <;> dsimp [mid,r] at * <;> omega
    · obtain ⟨i,hi,hx⟩ := gate_has_index p t v.1 hv.1
        (hv.2.2.resolve_left (by omega))
      have hd := hv.2.1
      obtain ⟨e,me,near⟩ := long_tips_covered p (h₀+1) k j (t+1) (by omega) v
        ⟨i,by omega,hx,by omega,by omega⟩
      exact ⟨e,List.mem_cons_of_mem _ me,near⟩
  · apply List.nodup_cons.mpr
    exact ⟨fun mem => (radii r mem).2 rfl,long_tip_distinct p _ k j _ (by omega)⟩
  · intro s mem
    simp only [List.map_cons,List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact rhi
    · exact (radii s mem).1

#print axioms long_terminal_cover
end AlternatingRake

namespace AlternatingRake
theorem tall_band_cover (p : Bool) (h t k : Nat) (tall : 2*k≤h)
    (total : rakeOrder p h t≤k*k)
    (ih : ∀ l<k, ∀ g, rakeOrder p g t≤l*l → HasCover p g t l) :
    HasCover p h t k := by
  have mpos : 2*(t+1)<k := by
    by_cases contra : k≤2*(t+1)
    · have a := Nat.mul_le_mul_right k contra
      have b := Nat.mul_le_mul_left (t+1) tall
      have identity : (2*(t+1))*k = (t+1)*(2*k) := by
        simp only [Nat.mul_assoc]
        ac_rfl
      rw [identity] at a
      unfold rakeOrder spineSize at total
      omega
    · omega
  let K := k-2*(t+1)
  have split : k=K+2*(t+1) := by dsimp [K]; omega
  by_cases shorten : 2*(k+K)≤h
  · let h₀ := h-2*(k+K)
    have he : h=h₀+2*(k+K) := by dsimp [h₀]; omega
    rw [he] at total ⊢
    exact long_shorten_cover p h₀ t k K split total (ih K (by omega) h₀)
  · let j := (h-2*k)/2
    let h₀ := h-2*(k+j)
    have he : h=h₀+2*(k+j) := by dsimp [h₀,j]; omega
    have small : h₀≤1 := by dsimp [h₀,j]; omega
    have room : j+2*(t+1)<k := by dsimp [j]; omega
    rw [he]
    exact long_terminal_cover p h₀ t k j small room

#print axioms tall_band_cover
end AlternatingRake

-- BoundaryTilePart
namespace AlternatingRake

def dividerPath (x i : Nat) : Pt := if i=0 then (x+1,0) else (x,i-1)
theorem divider_path_dist (x i j : Nat) :
    dist (dividerPath x i) (dividerPath x j) = ad i j := by
  by_cases a : i=0 <;> by_cases b : j=0 <;>
    simp [dividerPath,a,b,dist,ad] <;> omega

def boundaryBalls (p : Bool) (k m : Nat) : Balls :=
  (longTipBalls p 0 k 0 m).map (fun e => (dividerPath e.1.1 e.1.2,e.2))

theorem boundary_radii (p : Bool) (k m : Nat) :
    (boundaryBalls p k m).map Prod.snd = (longTipBalls p 0 k 0 m).map Prod.snd := by
  simp [boundaryBalls, Function.comp_def]

theorem boundary_path_cover (p : Bool) (k m i d : Nat)
    (room : 2*m≤k) (hi : i<m) (depth : d<2*k) :
    ∃ e ∈ boundaryBalls p k m, dist e.1 (dividerPath (gateAt p i) d) ≤ e.2 := by
  let x := gateAt p i
  let b := k-1-i
  have listMem (r : Nat) (mem : r ∈ List.range' (k-m) m ++ List.range' 0 m) :
      (dividerPath (longTipCenter p 0 k 0 m r).1 (longTipCenter p 0 k 0 m r).2,r)
        ∈ boundaryBalls p k m :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨r,mem,rfl⟩,rfl⟩
  by_cases low : d≤2*i
  · have me := listMem i (List.mem_append_right _ (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
    have mem : (dividerPath x i,i) ∈ boundaryBalls p k m := by
      simpa [longTipCenter,hi,x] using me
    exact ⟨_,mem,by change dist (dividerPath x i) (dividerPath x d)≤i
                    rw [divider_path_dist]; unfold ad; omega⟩
  · have me := listMem b (List.mem_append_left _ (List.mem_range'_1.mpr ⟨by dsimp [b]; omega,by dsimp [b]; omega⟩))
    have ix : k-1-b=i := by dsimp [b]; omega
    have nlow : ¬b<m := by dsimp [b]; omega
    have mem : (dividerPath x (2*i+1+b),b) ∈ boundaryBalls p k m := by
      simpa [longTipCenter,nlow,ix,x] using me
    exact ⟨_,mem,by change dist (dividerPath x (2*i+1+b)) (dividerPath x d)≤b
                    rw [divider_path_dist]; unfold ad b; omega⟩

theorem boundary_regular_cover (p : Bool) (h t k : Nat)
    (room : 2*(t+1)≤k) (fit : h+2≤2*k) : HasCover p h t k := by
  refine ⟨boundaryBalls p k (t+1),?_,?_,?_⟩
  · rintro ⟨x,d⟩ ⟨hx,hd,g⟩
    change x≤gateAt p t at hx
    change d≤h at hd
    change d=0 ∨ IsGate p x at g
    by_cases onGate : IsGate p x
    · obtain ⟨i,hi,q⟩ := gate_has_index p t x hx onGate
      have he : dividerPath (gateAt p i) (d+1)=(x,d) := by simp [dividerPath,q]
      rw [←he]
      exact boundary_path_cover p k (t+1) i (d+1) room (by omega) (by omega)
    · have dz := g.resolve_right onGate
      have xp : 0<x := by
        by_cases z : x=0
        · simp [z,IsGate] at onGate
        · omega
      have prev : IsGate p (x-1) := by
        cases p <;> simp [IsGate,gapStart] at onGate ⊢ <;> omega
      obtain ⟨i,hi,q⟩ := gate_has_index p t (x-1) (by omega) prev
      have he : dividerPath (gateAt p i) 0=(x,d) := by
        simp [dividerPath,←q,dz,Nat.sub_add_cancel xp]
      rw [←he]
      exact boundary_path_cover p k (t+1) i 0 room (by omega) (by omega)
  · rw [boundary_radii]
    exact long_tip_distinct p 0 k 0 (t+1) (by omega)
  · intro r mem
    rw [boundary_radii,long_tip_radii,List.mem_append] at mem
    rcases mem with a | b
    · have := List.mem_range'_1.mp a; omega
    · have := List.mem_range'_1.mp b; omega

#print axioms boundary_regular_cover
end AlternatingRake

-- BoundaryFullToothPart
namespace AlternatingRake

theorem boundary_full_tooth (p : Bool) (h t k : Nat)
    (eq : h+1=2*k) (room : 2*(t+1)≤k) (total : rakeOrder p h t≤k*k) :
    HasCover p h t k := by
  let front := longTipBalls p 0 k 0 (t+1)
  have frontND : (front.map Prod.snd).Nodup :=
    long_tip_distinct p 0 k 0 (t+1) (by omega)
  have frontRad : ∀ r ∈ front.map Prod.snd, r<k := by
    intro r me
    change r ∈ (longTipBalls p 0 k 0 (t+1)).map Prod.snd at me
    rw [long_tip_radii,List.mem_append] at me
    rcases me with a | b
    · have := List.mem_range'_1.mp a; omega
    · have := List.mem_range'_1.mp b; omega
  have tooth (v : Pt) (hv : RakePoint (IsGate p) (gateAt p t) h v)
      (g : IsGate p v.1) :
      ∃ e ∈ front, dist e.1 v≤e.2 := by
    obtain ⟨i,hi,hx⟩ := gate_has_index p t v.1 hv.1 g
    have vd := hv.2.1
    exact long_tips_covered p 0 k 0 (t+1) (by omega) v
      ⟨i,by omega,hx,by omega,by omega⟩
  by_cases exactFit : k=2*(t+1)
  · have cost : (t+1)*(h+1)=k*k := by
      rw [eq,← Nat.mul_assoc, Nat.mul_comm (t+1) 2,←exactFit]
    have bound : spineSize p t≤t+1 := by
      unfold rakeOrder at total
      rw [Nat.mul_add,Nat.mul_one] at cost
      omega
    have spine := (spine_bounds p t).2
    have short : t≤1 := by omega
    refine ⟨front, ?_, frontND, frontRad⟩
    intro v hv
    have gx := hv.1
    have gb : gateAt p t≤t := by unfold spineSize at bound; omega
    exact tooth v hv (by
      have two : t=0 ∨ t=1 := by omega
      rcases two with rfl | rfl <;> cases p <;>
        simp [gateAt,gapStart] at gx gb <;> simp [IsGate,gapStart] <;> omega)
  · let mid := gateAt p t/2
    let spare := k-(t+1)-1
    have spareHi : spare<k := by dsimp [spare]; omega
    have spareLo : t+1≤spare := by dsimp [spare]; omega
    have spine : 2*(gateAt p t+1)≤3*(t+1) := (spine_bounds p t).1
    refine ⟨((mid,0),spare)::front, ?_, ?_, ?_⟩
    · intro v hv
      by_cases g : IsGate p v.1
      · obtain ⟨e,me,near⟩ := tooth v hv g
        exact ⟨e,List.mem_cons_of_mem _ me,near⟩
      · rcases v with ⟨x,d⟩
        have hx := hv.1
        change x≤gateAt p t at hx
        have hd : d=0 := hv.2.2.resolve_right g
        subst d
        refine ⟨((mid,0),spare),by simp,?_⟩
        change dist (mid,0) (x,0)≤spare
        by_cases near : mid=x <;> simp [dist,ad,near] <;> dsimp [mid,spare] at * <;> omega
    · apply List.nodup_cons.mpr
      refine ⟨?_,frontND⟩
      intro me
      change spare ∈ (longTipBalls p 0 k 0 (t+1)).map Prod.snd at me
      rw [long_tip_radii,List.mem_append] at me
      rcases me with a | b
      · have := List.mem_range'_1.mp a
        dsimp [spare] at *
        omega
      · have := List.mem_range'_1.mp b; omega
    · intro s mem
      simp only [List.map_cons,List.mem_cons] at mem
      rcases mem with rfl | m
      · exact spareHi
      · exact frontRad s m

#print axioms boundary_full_tooth
end AlternatingRake

-- BoundaryExceptionPart
namespace AlternatingRake

private theorem finite_boundary_cover (p : Bool) (h t k : Nat) (bs : Balls)
    (nd : (bs.map Prod.snd).Nodup) (hi : ∀ r ∈ bs.map Prod.snd, r<k)
    (test : ∀ x : Fin (gateAt p t+1), ∀ d : Fin (h+1),
      RakePoint (IsGate p) (gateAt p t) h (x.val,d.val) →
      ∃ e ∈ bs, dist e.1 (x.val,d.val)≤e.2) : HasCover p h t k := by
  refine ⟨bs,?_,nd,hi⟩
  rintro ⟨x,d⟩ hv
  exact test ⟨x,by have := hv.1; omega⟩ ⟨d,by have := hv.2.1; omega⟩ hv

private theorem boundary_cert_0_0 : HasCover false 0 0 1 := by
  apply finite_boundary_cover _ _ _ _ [((0,0),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem boundary_cert_1_0 : HasCover true 0 0 1 := by
  apply finite_boundary_cover _ _ _ _ [((0,0),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem boundary_cert_0_1 : HasCover false 3 1 3 := by
  apply finite_boundary_cover _ _ _ _ [((0,0),2),((1,2),1),((0,3),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem boundary_cert_1_1 : HasCover true 3 1 3 := by
  apply finite_boundary_cover _ _ _ _ [((0,0),2),((2,2),1),((0,3),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem boundary_cert_0_2 : HasCover false 7 2 5 := by
  apply finite_boundary_cover _ _ _ _ [((1,3),4),((0,7),0),((0,3),3),((3,6),1),((3,2),2)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem boundary_cert_1_2 : HasCover true 7 2 5 := by
  apply finite_boundary_cover _ _ _ _ [((0,3),4),((2,7),0),((2,3),3),((3,6),1),((3,2),2)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem boundary_cert_0_3 : HasCover false 11 3 7 := by
  apply finite_boundary_cover _ _ _ _ [((1,5),6),((0,11),0),((0,5),5),((3,10),1),((3,4),4),((4,9),2),((4,3),3)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

theorem boundary_odd_exception (p : Bool) (h t k : Nat)
    (hk : k=2*t+1) (hh : h+3=2*k) (total : rakeOrder p h t≤k*k) :
    HasCover p h t k := by
  have prod : k*k=(t+1)*(h+1)+1 := by
    have he : h+1=4*t := by omega
    rw [he,hk]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    have mono : 2*t*(2*t)=t*(4*t) := by
      calc
        (2*t)*(2*t) = (2*2)*(t*t) := by ac_rfl
        _ = t*(4*t) := by change 4*(t*t)=t*(4*t); ac_rfl
    rw [mono]
    omega
  have cap : spineSize p t≤t+2 := by
    unfold rakeOrder at total
    rw [Nat.mul_add,Nat.mul_one] at prod
    omega
  have low := (spine_bounds p t).2
  have casesT : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases casesT with rfl|rfl|rfl|rfl
  · omega
  · have ke : k=3 := by omega
    have he : h=3 := by omega
    subst k; subst h
    cases p
    · exact boundary_cert_0_1
    · exact boundary_cert_1_1
  · have ke : k=5 := by omega
    have he : h=7 := by omega
    subst k; subst h
    cases p
    · exact boundary_cert_0_2
    · exact boundary_cert_1_2
  · have ke : k=7 := by omega
    have he : h=11 := by omega
    subst k; subst h
    cases p
    · exact boundary_cert_0_3
    · simp [spineSize,gateAt,gapStart] at cap

#print axioms boundary_odd_exception
end AlternatingRake

-- BoundaryUnifiedPart
namespace AlternatingRake

theorem boundary_band_cover (p : Bool) (h t k : Nat) (base : 3≤k)
    (lo : 2*k≤h+3) (hi : h<2*k) (total : rakeOrder p h t≤k*k) :
    HasCover p h t k := by
  have lower : (t+1)*(h+1)≤k*k := by
    have gate := gateAt_ge_index p t
    have order := total
    unfold rakeOrder spineSize at order
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have doubled : (2*(t+1))*(h+1)≤2*(k*k) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 lower
  by_cases room : 2*(t+1)≤k
  · by_cases maxH : h+1=2*k
    · exact boundary_full_tooth p h t k maxH room total
    · exact boundary_regular_cover p h t k room (by omega)
  · have notHigher : ¬ 2*k-1≤h+1 := by
      intro higher
      have a := Nat.mul_le_mul_right (2*k-1) (show k+1≤2*(t+1) by omega)
      have b := Nat.mul_le_mul_left (2*(t+1)) higher
      have ident : (k+1)*(2*k-1)+(k+1)=2*(k*k)+2*k := by
        have he : 2*k-1+1=2*k := by omega
        calc
          (k+1)*(2*k-1)+(k+1) = (k+1)*(2*k-1+1) := by simp [Nat.mul_add]
          _ = 2*(k*k)+2*k := by rw [he]; simp [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]; ac_rfl
      omega
    have oddRoom : 2*(t+1)=k+1 := by
      by_cases problem : k+2≤2*(t+1)
      · have a := Nat.mul_le_mul_right (h+1) problem
        have he : h+1+2=2*k := by omega
        have ident : (k+2)*(h+1)+2*(k+2)=2*(k*k)+4*k := by
          calc
            (k+2)*(h+1)+2*(k+2) = (k+2)*(h+1+2) := by
              rw [Nat.mul_add (k+2) (h+1) 2,Nat.mul_comm 2 (k+2)]
            _ = 2*(k*k)+4*k := by
              rw [he, Nat.add_mul]
              have l : k*(2*k)=2*(k*k) := by ac_rfl
              have r : 2*(2*k)=4*k := by rw [← Nat.mul_assoc]
              rw [l,r]
        omega
      · omega
    exact boundary_odd_exception p h t k (by omega) (by omega) total

/-- All non-short branches at once, leaving only the short cases and small k. -/
theorem nonsmall_nonshort_cover (p : Bool) (h t k : Nat)
    (base : 3≤k) (notShort : k≤h+1) (total : rakeOrder p h t≤k*k)
    (ih : ∀ l<k, ∀ q g m, rakeOrder q g m≤l*l → HasCover q g m l) :
    HasCover p h t k := by
  by_cases tall : 2*k≤h
  · exact tall_band_cover p h t k tall total (fun l hl g => ih l hl p g t)
  · by_cases boundary : 2*k≤h+3
    · exact boundary_band_cover p h t k base boundary (by omega) total
    · let j := 2*k-(h+1)
      exact middle_band_cover p h k j t (by dsimp [j]; omega)
        (by dsimp [j]; omega) (by dsimp [j]; omega) total
        (fun l hl q m => ih l hl q h m)

#print axioms nonsmall_nonshort_cover
end AlternatingRake

-- ShortUnifiedPart
namespace AlternatingRake

/-- Shorten a complete middle-prefix template instead of making a second
construction for short branches when there are at most k teeth. -/
theorem few_short_cover (p : Bool) (h t k : Nat) (base : 3≤k)
    (height : h≤k-1) (count : t<k) : HasCover p h t k := by
  obtain ⟨front,cov,radii⟩ := middle_prefix_all p (k-1) k k (by omega)
    (by omega) base
  have span := gate_strict p t k count
  refine ⟨front, ?_, ?_, ?_⟩
  · intro v hv
    exact cov v ⟨Nat.lt_of_le_of_lt hv.1 span, Nat.le_trans hv.2.1 height,hv.2.2⟩
  · rw [radii]
    exact List.nodup_range'
  · intro r mem
    rw [radii,List.mem_range'_1] at mem
    omega

theorem short_band_cover (p : Bool) (h t k : Nat) (base : 3≤k)
    (height : h+2≤k) (total : rakeOrder p h t≤k*k)
    (ih : ∀ l<k, ∀ q g m, rakeOrder q g m≤l*l → HasCover q g m l)
    (lowHeight : h≤4 → HasCover p h t k) : HasCover p h t k := by
  by_cases count : t<k
  · exact few_short_cover p h t k base (by omega) count
  · by_cases small : h≤4
    · exact lowHeight small
    · exact many_short_cover p h t k (by omega) height (by omega) total
        (fun l hl q m => ih l hl q h m)

#print axioms short_band_cover
end AlternatingRake

namespace AlternatingRake
/-- The remaining facts needed for the full coordinate theorem all have
height at most four, even after recursive height changes. -/
theorem all_cover_from_low
    (low : ∀ p h t k, h≤4 → rakeOrder p h t≤k*k → HasCover p h t k)
    (k : Nat) : ∀ p h t, rakeOrder p h t≤k*k → HasCover p h t k := by
  induction k using Nat.strongRecOn with
  | ind k hyp =>
    intro p h t total
    by_cases small : h≤4
    · exact low p h t k small total
    have large : 3≤k := by
      by_cases tiny : k≤2
      · have hk := Nat.mul_le_mul tiny tiny
        have ht : h≤(t+1)*h := by
          simpa using Nat.mul_le_mul_right h (show 1≤t+1 by omega)
        unfold rakeOrder at total
        omega
      · omega
    by_cases sh : h+2≤k
    · exact short_band_cover p h t k large sh total hyp (fun lowH => low p h t k lowH total)
    · exact nonsmall_nonshort_cover p h t k large (by omega) total hyp

#print axioms all_cover_from_low
end AlternatingRake

-- LowSpinePart
namespace AlternatingRake

theorem zero_height_cover (p : Bool) (t k : Nat)
    (total : rakeOrder p 0 t≤k*k) : HasCover p 0 t k :=
  spine_tile_cover (IsGate p) (gateAt p t) 0 k (by omega)
    (by simpa [rakeOrder,spineSize] using total)

private theorem short_slack (d : Nat) (large : 5≤d) :
    6*d+12≤2*(d*d) := by
  let u := d-5
  have hu : d=u+5 := by dsimp [u]; omega
  rw [hu]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  omega

private theorem low_spine_budget (h d : Nat) (low : h≤4) (large : 5≤d) :
    3*((d+h)*(d+h))≤(2*h+3)*(d*d) := by
  have slack := short_slack d large
  have scale := Nat.mul_le_mul_left h (show 6*d+3*h≤2*(d*d) by omega)
  have el : 3*((d+h)*(d+h)) = 3*(d*d)+h*(6*d+3*h) := by
    calc
      3*((d+h)*(d+h)) = 3*(d*d)+3*(d*h)+3*(h*d)+3*(h*h) := by
        simp only [Nat.mul_add,Nat.add_mul]; ac_rfl
      _ = 3*(d*d)+h*(6*d+3*h) := by
        have six : 6*d = 3*d+3*d := by
          change (3+3)*d=3*d+3*d
          exact Nat.add_mul _ _ _
        rw [six]
        simp only [Nat.mul_add]; ac_rfl
  have er : (2*h+3)*(d*d)=3*(d*d)+h*(2*(d*d)) := by
    simp only [Nat.add_mul]; ac_rfl
  omega

theorem low_height_large_budget (p : Bool) (h t k : Nat)
    (low : h≤4) (large : h+5≤k) (total : rakeOrder p h t≤k*k) :
    HasCover p h t k := by
  let d := k-h
  have eq : d+h=k := by dsimp [d]; omega
  have budget := low_spine_budget h d low (by dsimp [d]; omega)
  rw [eq] at budget
  have scale := Nat.mul_le_mul_right h (spine_bounds p t).1
  have scaledOrder := Nat.mul_le_mul_left 3 total
  rw [rakeOrder,Nat.mul_add,← Nat.mul_assoc] at scaledOrder
  have ident : (2*h+3)*spineSize p t =
      (2*spineSize p t)*h+3*spineSize p t := by
    simp only [Nat.add_mul]; ac_rfl
  have le : (2*h+3)*spineSize p t≤(2*h+3)*(d*d) := by
    rw [ident]
    omega
  exact spine_tile_cover (IsGate p) (gateAt p t) h k (by omega)
    (Nat.le_of_mul_le_mul_left le (by omega))

#print axioms zero_height_cover
#print axioms low_height_large_budget
end AlternatingRake

-- LowFinitePart
namespace AlternatingRake

private theorem low_cert_0_1_2 : HasCover false 1 1 2 := by
  apply finite_boundary_cover _ _ _ _ [((0,0),1),((1,1),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_1_2 : HasCover true 1 0 2 := by
  apply finite_boundary_cover _ _ _ _ [((0,0),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_1_3 : HasCover false 1 3 3 := by
  apply finite_boundary_cover _ _ _ _ [((2,0),2),((0,0),1),((4,1),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_1_3 : HasCover true 1 2 3 := by
  apply finite_boundary_cover _ _ _ _ [((1,0),2),((3,0),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_1_4 : HasCover false 1 5 4 := by
  apply finite_boundary_cover _ _ _ _ [((2,0),3),((6,0),2)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_1_4 : HasCover true 1 5 4 := by
  apply finite_boundary_cover _ _ _ _ [((2,0),3),((6,0),2),((8,0),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_1_5 : HasCover false 1 9 5 := by
  apply finite_boundary_cover _ _ _ _ [((3,0),4),((9,0),3),((12,0),2)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_1_5 : HasCover true 1 9 5 := by
  apply finite_boundary_cover _ _ _ _ [((3,0),4),((9,0),3),((13,0),2)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_2_2 : HasCover false 2 0 2 := by
  apply finite_boundary_cover _ _ _ _ [((0,1),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_2_2 : HasCover true 2 0 2 := by
  apply finite_boundary_cover _ _ _ _ [((0,1),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_2_3 : HasCover false 2 1 3 := by
  apply finite_boundary_cover _ _ _ _ [((0,0),2),((1,1),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_2_3 : HasCover true 2 1 3 := by
  apply finite_boundary_cover _ _ _ _ [((0,0),2),((2,1),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_2_4 : HasCover false 2 3 4 := by
  apply finite_boundary_cover _ _ _ _ [((2,0),3),((0,0),2),((4,1),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_2_4 : HasCover true 2 3 4 := by
  apply finite_boundary_cover _ _ _ _ [((2,0),3),((5,0),2),((0,1),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_2_5 : HasCover false 2 6 5 := by
  apply finite_boundary_cover _ _ _ _ [((4,0),4),((8,0),3),((0,0),2),((1,1),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_2_5 : HasCover true 2 6 5 := by
  apply finite_boundary_cover _ _ _ _ [((4,0),4),((8,0),3),((0,0),2)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_2_6 : HasCover false 2 9 6 := by
  apply finite_boundary_cover _ _ _ _ [((3,0),5),((9,0),4),((12,0),3)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_2_6 : HasCover true 2 9 6 := by
  apply finite_boundary_cover _ _ _ _ [((3,0),5),((9,0),4),((13,0),3)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_3_2 : HasCover false 3 0 2 := by
  apply finite_boundary_cover _ _ _ _ [((0,1),1),((0,3),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_3_2 : HasCover true 3 0 2 := by
  apply finite_boundary_cover _ _ _ _ [((0,1),1),((0,3),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_3_3 : HasCover false 3 1 3 := by
  apply finite_boundary_cover _ _ _ _ [((0,0),2),((1,2),1),((0,3),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_3_3 : HasCover true 3 1 3 := by
  apply finite_boundary_cover _ _ _ _ [((0,0),2),((2,2),1),((0,3),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_3_4 : HasCover false 3 2 4 := by
  apply finite_boundary_cover _ _ _ _ [((1,0),3),((3,1),2),((0,2),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_3_4 : HasCover true 3 2 4 := by
  apply finite_boundary_cover _ _ _ _ [((2,0),3),((0,1),2),((3,2),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_3_5 : HasCover false 3 4 5 := by
  apply finite_boundary_cover _ _ _ _ [((2,0),4),((6,0),3),((0,1),2),((4,2),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_3_5 : HasCover true 3 4 5 := by
  apply finite_boundary_cover _ _ _ _ [((3,0),4),((0,0),3),((6,1),2),((5,2),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_3_6 : HasCover false 3 7 6 := by
  apply finite_boundary_cover _ _ _ _ [((5,0),5),((0,0),4),((9,0),3),((10,1),2)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_3_6 : HasCover true 3 7 6 := by
  apply finite_boundary_cover _ _ _ _ [((5,0),5),((9,0),4),((0,0),3),((2,1),2),((11,2),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_3_7 : HasCover false 3 10 7 := by
  apply finite_boundary_cover _ _ _ _ [((3,0),6),((9,0),5),((13,0),4),((15,0),3)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_3_7 : HasCover true 3 10 7 := by
  apply finite_boundary_cover _ _ _ _ [((3,0),6),((9,0),5),((13,0),4),((15,0),3)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_4_3 : HasCover false 4 0 3 := by
  apply finite_boundary_cover _ _ _ _ [((0,2),2)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_4_3 : HasCover true 4 0 3 := by
  apply finite_boundary_cover _ _ _ _ [((0,2),2)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_4_4 : HasCover false 4 2 4 := by
  apply finite_boundary_cover _ _ _ _ [((1,0),3),((3,2),2),((0,3),1),((1,4),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_4_4 : HasCover true 4 2 4 := by
  apply finite_boundary_cover _ _ _ _ [((2,0),3),((0,2),2),((3,3),1),((2,4),0)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_4_5 : HasCover false 4 3 5 := by
  apply finite_boundary_cover _ _ _ _ [((1,0),4),((4,1),3),((3,2),2),((0,3),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_4_5 : HasCover true 4 3 5 := by
  apply finite_boundary_cover _ _ _ _ [((2,0),4),((5,1),3),((0,2),2),((3,3),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_4_6 : HasCover false 4 5 6 := by
  apply finite_boundary_cover _ _ _ _ [((3,0),5),((6,0),4),((0,1),3),((1,2),2),((7,3),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_4_6 : HasCover true 4 5 6 := by
  apply finite_boundary_cover _ _ _ _ [((4,0),5),((0,0),4),((8,1),3),((2,2),2),((6,3),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_4_7 : HasCover false 4 8 7 := by
  apply finite_boundary_cover _ _ _ _ [((5,0),6),((10,0),5),((0,0),4),((1,1),3),((12,2),2)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_4_7 : HasCover true 4 8 7 := by
  apply finite_boundary_cover _ _ _ _ [((6,0),6),((10,0),5),((0,0),4),((2,1),3),((3,2),2),((12,3),1)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_0_4_8 : HasCover false 4 10 8 := by
  apply finite_boundary_cover _ _ _ _ [((3,0),7),((9,0),6),((13,0),5),((15,0),4)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

private theorem low_cert_1_4_8 : HasCover true 4 10 8 := by
  apply finite_boundary_cover _ _ _ _ [((3,0),7),((9,0),6),((13,0),5),((15,0),4)]
  · decide +kernel
  · decide +kernel
  · unfold RakePoint IsGate
    decide +kernel

theorem low_height_finite (p : Bool) (h t k : Nat) (pos : 1≤h) (low : h≤4)
    (small : k<h+5) (total : rakeOrder p h t≤k*k) : HasCover p h t k := by
  have kp : 1≤k := by
    by_cases kz : k=0
    · subst k
      simp [rakeOrder,spineSize] at total
    · omega
  have cases_h : h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
  rcases cases_h with rfl | rfl | rfl | rfl
  ·
    have cases_k : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases cases_k with rfl | rfl | rfl | rfl | rfl
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        omega
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        omega
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤1) low_cert_0_1_2
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤0) low_cert_1_1_2
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤3) low_cert_0_1_3
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤2) low_cert_1_1_3
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤5) low_cert_0_1_4
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤5) low_cert_1_1_4
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤9) low_cert_0_1_5
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤9) low_cert_1_1_5
  ·
    have cases_k : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        omega
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        omega
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤0) low_cert_0_2_2
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤0) low_cert_1_2_2
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤1) low_cert_0_2_3
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤1) low_cert_1_2_3
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤3) low_cert_0_2_4
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤3) low_cert_1_2_4
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤6) low_cert_0_2_5
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤6) low_cert_1_2_5
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤9) low_cert_0_2_6
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤9) low_cert_1_2_6
  ·
    have cases_k : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        omega
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        omega
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤0) low_cert_0_3_2
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤0) low_cert_1_3_2
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤1) low_cert_0_3_3
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤1) low_cert_1_3_3
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤2) low_cert_0_3_4
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤2) low_cert_1_3_4
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤4) low_cert_0_3_5
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤4) low_cert_1_3_5
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤7) low_cert_0_3_6
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤7) low_cert_1_3_6
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤10) low_cert_0_3_7
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤10) low_cert_1_3_7
  ·
    have cases_k : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        omega
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        omega
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        omega
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        omega
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤0) low_cert_0_4_3
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤0) low_cert_1_4_3
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤2) low_cert_0_4_4
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤2) low_cert_1_4_4
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤3) low_cert_0_4_5
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤3) low_cert_1_4_5
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤5) low_cert_0_4_6
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤5) low_cert_1_4_6
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤8) low_cert_0_4_7
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤8) low_cert_1_4_7
    · cases p
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤10) low_cert_0_4_8
      · simp [rakeOrder,spineSize,gateAt,gapStart,Nat.add_mul] at total
        exact hasCover_of_template _ _ _ _ _ _ (by omega) (by omega : t≤10) low_cert_1_4_8

theorem alternating_rake_cover (p : Bool) (h t k : Nat)
    (total : rakeOrder p h t≤k*k) : HasCover p h t k := by
  apply all_cover_from_low ?_ k p h t total
  intro q g n l tiny order
  by_cases z : g=0
  · subst g
    exact zero_height_cover q n l order
  · by_cases large : g+5≤l
    · exact low_height_large_budget q g n l tiny large order
    · exact low_height_finite q g n l (by omega) tiny (by omega) order

theorem alternating_rake_cover_on_vertices (p : Bool) (h t k : Nat)
    (total : rakeOrder p h t≤k*k) :
    ∃ bs : Balls, Covers (RakePoint (IsGate p) (gateAt p t) h) bs ∧
      (bs.map Prod.snd).Nodup ∧ (∀ r ∈ bs.map Prod.snd, r<k) ∧
      ∀ e ∈ bs, RakePoint (IsGate p) (gateAt p t) h e.1 :=
  hasCover_with_centers p h t k (alternating_rake_cover p h t k total)

#print axioms alternating_rake_cover_on_vertices
end AlternatingRake

-- GraphWalkPart
namespace AlternatingRake
def RakeAdj (p : Bool) (last h : Nat) (u v : Pt) : Prop :=
  RakePoint (IsGate p) last h u ∧ RakePoint (IsGate p) last h v ∧
    ((u.1=v.1 ∧ ad u.2 v.2=1) ∨
     (u.2=0 ∧ v.2=0 ∧ ad u.1 v.1=1))

inductive Steps (adj : Pt → Pt → Prop) : Nat → Pt → Pt → Prop
  | zero (u : Pt) : Steps adj 0 u u
  | next {n u v w} : Steps adj n u v → adj v w → Steps adj (n+1) u w

theorem Steps.join {adj : Pt → Pt → Prop} {m n u v w}
    (a : Steps adj m u v) (b : Steps adj n v w) : Steps adj (m+n) u w := by
  induction b with
  | zero => simpa using a
  | next _ edge ih => exact Steps.next (ih a) edge

theorem Steps.reverse {adj : Pt → Pt → Prop}
    (symm : ∀ {u v}, adj u v → adj v u) {n u v} (a : Steps adj n u v) :
    Steps adj n v u := by
  induction a with
  | zero => exact Steps.zero _
  | next _ edge ih =>
    simpa [Nat.add_comm] using (Steps.next (Steps.zero _) (symm edge)).join ih

theorem Steps.chain {adj : Pt → Pt → Prop} (f : Nat → Pt) (n : Nat)
    (edge : ∀ i<n, adj (f i) (f (i+1))) : Steps adj n (f 0) (f n) := by
  induction n with
  | zero => exact Steps.zero _
  | succ n ih => exact Steps.next (ih (fun i hi => edge i (by omega))) (edge n (by omega))

theorem rake_adj_symm (p : Bool) (last h : Nat) {u v}
    (e : RakeAdj p last h u v) : RakeAdj p last h v u := by
  obtain ⟨hu,hv,e⟩ := e
  refine ⟨hv,hu,?_⟩
  rcases e with ⟨same,one⟩ | ⟨zu,zv,one⟩
  · exact Or.inl ⟨same.symm,by simpa [ad,Nat.add_comm] using one⟩
  · exact Or.inr ⟨zv,zu,by simpa [ad,Nat.add_comm] using one⟩

theorem vertical_steps (p : Bool) (last h x a b : Nat)
    (hv : RakePoint (IsGate p) last h (x,b)) (ab : a≤b) :
    Steps (RakeAdj p last h) (b-a) (x,a) (x,b) := by
  have endpoint : a+(b-a)=b := by omega
  have chain := Steps.chain (adj := RakeAdj p last h) (fun i => (x,a+i)) (b-a)
    (fun i hi => by
      have point (d : Nat) (hd : d≤b) : RakePoint (IsGate p) last h (x,d) := by
        obtain ⟨hx,hb,g⟩ := hv
        refine ⟨hx,by simp only at hb ⊢; omega,?_⟩
        rcases g with bz | gate
        · exact Or.inl (by simp only at bz ⊢; omega)
        · exact Or.inr gate
      exact ⟨point _ (by omega),point _ (by omega),Or.inl ⟨rfl,by simp [ad]; omega⟩⟩)
  simpa only [Nat.add_zero,endpoint] using chain

theorem spine_steps (p : Bool) (last h x y : Nat) (xy : x≤y) (hy : y≤last) :
    Steps (RakeAdj p last h) (y-x) (x,0) (y,0) := by
  have endpoint : x+(y-x)=y := by omega
  have chain := Steps.chain (adj := RakeAdj p last h) (fun i => (x+i,0)) (y-x)
    (fun i hi => by
      have ground (z : Nat) (hz : z≤last) :
          RakePoint (IsGate p) last h (z,0) := ⟨hz,by simp,Or.inl rfl⟩
      exact ⟨ground _ (by omega),ground _ (by omega),
        Or.inr ⟨rfl,rfl,by simp [ad]; omega⟩⟩)
  simpa only [Nat.add_zero,endpoint] using chain

/-- The coordinate formula is realized by a walk on the actual rake. -/
theorem coordinate_walk (p : Bool) (last h : Nat) (u v : Pt)
    (hu : RakePoint (IsGate p) last h u) (hv : RakePoint (IsGate p) last h v) :
    Steps (RakeAdj p last h) (dist u v) u v := by
  rcases u with ⟨x,d⟩
  rcases v with ⟨y,e⟩
  by_cases same : x=y
  · subst y
    by_cases de : d≤e
    · simpa [dist,ad,show d-e=0 by omega] using vertical_steps p last h x d e hv de
    · simpa [dist,ad,show e-d=0 by omega] using
        (vertical_steps p last h x e d hu (by omega)).reverse (rake_adj_symm p last h)
  · have down := (vertical_steps p last h x 0 d hu (by omega)).reverse (rake_adj_symm p last h)
    have up := vertical_steps p last h y 0 e hv (by omega)
    have sx : x≤last := hu.1
    have sy : y≤last := hv.1
    by_cases xy : x≤y
    · have walk := (down.join (spine_steps p last h x y xy sy)).join up
      simpa [dist,ad,same,show x-y=0 by omega,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using walk
    · have across := (spine_steps p last h y x (by omega) sx).reverse (rake_adj_symm p last h)
      have walk := (down.join across).join up
      simpa [dist,ad,same,show y-x=0 by omega,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using walk

#print axioms coordinate_walk
end AlternatingRake

-- BurningSchedulePart
namespace AlternatingRake

def Spread (adj : Pt → Pt → Prop) (burnt : Pt → Prop) (v : Pt) : Prop :=
  burnt v ∨ ∃ u, burnt u ∧ adj u v

noncomputable def chooseIgnition (valid : Pt → Prop) (afterSpread : Pt → Prop)
    (target : Option Pt) : Option Pt := by
  classical
  exact if good : ∃ x, target=some x ∧ valid x ∧ ¬ afterSpread x then
    some (Classical.choose good)
  else if any : ∃ x, valid x ∧ ¬ afterSpread x then
    some (Classical.choose any)
  else none

theorem ignition_some (valid s : Pt → Prop) (target : Option Pt) (v : Pt)
    (eq : chooseIgnition valid s target=some v) : valid v ∧ ¬s v := by
  unfold chooseIgnition at eq
  split at eq
  · rename_i good
    have h := Classical.choose_spec good
    have ev := Option.some.inj eq
    rw [ev] at h
    exact h.2
  · split at eq
    · rename_i any
      have h := Classical.choose_spec any
      have ev := Option.some.inj eq
      rwa [ev] at h
    · contradiction

theorem ignition_none (valid s : Pt → Prop) (target : Option Pt)
    (eq : chooseIgnition valid s target=none) : ∀ v, valid v → s v := by
  unfold chooseIgnition at eq
  split at eq
  · contradiction
  · split at eq
    · contradiction
    · rename_i no
      intro v hv
      apply Classical.byContradiction
      intro h
      exact no ⟨v,hv,h⟩

theorem target_burns (valid s : Pt → Prop) (v : Pt) (hv : valid v) :
    s v ∨ chooseIgnition valid s (some v)=some v := by
  by_cases yes : s v
  · exact Or.inl yes
  · apply Or.inr
    have good : ∃ x, some v = some x ∧ valid x ∧ ¬s x := ⟨v,rfl,hv,yes⟩
    have ev := Option.some.inj (Classical.choose_spec good).1
    unfold chooseIgnition
    split
    · rename_i ok
      have eq := (Classical.choose_spec ok).1
      exact eq.symm
    · contradiction

noncomputable def Burnt (valid : Pt → Prop) (adj : Pt → Pt → Prop)
    (targets : Nat → Option Pt) : Nat → Pt → Prop
  | 0 => fun _ => False
  | n+1 => fun v => Spread adj (Burnt valid adj targets n) v ∨
      chooseIgnition valid (Spread adj (Burnt valid adj targets n)) (targets n)=some v

def LegalBurn (valid : Pt → Prop) (adj : Pt → Pt → Prop) (k : Nat) : Prop :=
  ∃ states : Nat → Pt → Prop, ∃ ignition : Nat → Option Pt,
    (∀ v, ¬states 0 v) ∧
    (∀ n<k, (∀ v, ignition n=some v → valid v ∧ ¬ Spread adj (states n) v) ∧
      (ignition n=none → ∀ v, valid v → Spread adj (states n) v) ∧
      (∀ v, states (n+1) v ↔ Spread adj (states n) v ∨ ignition n=some v)) ∧
    (∀ v, valid v → states k v)

theorem burnt_monotone (valid : Pt → Prop) (adj : Pt → Pt → Prop) (targets : Nat → Option Pt)
    {n m : Nat} (le : n≤m) {v : Pt} (atN : Burnt valid adj targets n v) :
    Burnt valid adj targets m v := by
  induction le with
  | refl => exact atN
  | step _ ih => exact Or.inl (Or.inl ih)

theorem burnt_along (valid : Pt → Prop) (adj : Pt → Pt → Prop)
    (targets : Nat → Option Pt) (start : Nat) {l u v} (path : Steps adj l u v)
    (atStart : Burnt valid adj targets start u) : Burnt valid adj targets (start+l) v := by
  induction path with
  | zero => exact atStart
  | next _ edge ih => exact Or.inl (Or.inr ⟨_,ih atStart,edge⟩)

theorem cover_to_legal_burn (valid : Pt → Prop) (adj : Pt → Pt → Prop)
    (k : Nat) (bs : Balls) (centers : ∀ e ∈ bs, valid e.1)
    (nd : (bs.map Prod.snd).Nodup)
    (radii : ∀ e ∈ bs, e.2<k)
    (cover : ∀ v, valid v → ∃ e ∈ bs, ∃ l≤e.2, Steps adj l e.1 v) :
    LegalBurn valid adj k := by
  classical
  have unique (a b : Pt × Nat) (ha : a∈bs) (hb : b∈bs) (eq : a.2=b.2) : a=b := by
    clear centers radii cover
    induction bs with
    | nil => simp at ha
    | cons s rest ih =>
      simp only [List.map_cons,List.nodup_cons] at nd
      rw [List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨b,hb,eq.symm⟩))
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨a,ha,eq⟩))
      · exact ih nd.2 ha hb
  let targets : Nat → Option Pt := fun n =>
    if yes : ∃ e ∈ bs, n=k-1-e.2 then some (Classical.choose yes).1 else none
  have target (e : Pt × Nat) (me : e∈bs) : targets (k-1-e.2)=some e.1 := by
    have yes : ∃ a ∈ bs, k-1-e.2=k-1-a.2 := ⟨e,me,rfl⟩
    dsimp [targets]
    rw [dif_pos yes]
    let a := Classical.choose yes
    obtain ⟨ma,ea⟩ := Classical.choose_spec yes
    have ra := radii a ma
    have re := radii e me
    have hEq := unique a e ma me (by change k-1-e.2=k-1-a.2 at ea; omega)
    exact congrArg (fun x : Pt × Nat => some x.1) hEq
  let states := Burnt valid adj targets
  let ignition := fun n => chooseIgnition valid (Spread adj (states n)) (targets n)
  refine ⟨states,ignition,(by simp [states,Burnt]),?_,?_⟩
  · intro n _
    exact ⟨ignition_some _ _ _, ignition_none _ _ _, fun _ => Iff.rfl⟩
  · intro v hv
    obtain ⟨e,me,l,le,path⟩ := cover v hv
    have fire : states ((k-1-e.2)+1) e.1 := by
      change Spread adj (states (k-1-e.2)) e.1 ∨ ignition (k-1-e.2)=some e.1
      unfold ignition
      rw [target e me]
      exact target_burns _ _ _ (centers e me)
    have reached := burnt_along valid adj targets _ path fire
    have r := radii e me
    exact burnt_monotone valid adj targets (by omega) reached

theorem alternating_rake_legal_burn (p : Bool) (h t k : Nat)
    (total : rakeOrder p h t≤k*k) :
    LegalBurn (RakePoint (IsGate p) (gateAt p t) h) (RakeAdj p (gateAt p t) h) k := by
  obtain ⟨bs,cov,nd,rad,centers⟩ := alternating_rake_cover_on_vertices p h t k total
  apply cover_to_legal_burn _ _ k bs centers nd (fun e m => rad e.2 (List.mem_map.mpr ⟨e,m,rfl⟩))
  intro v hv
  obtain ⟨e,me,near⟩ := cov v hv
  exact ⟨e,me,dist e.1 v,near,coordinate_walk p (gateAt p t) h e.1 v (centers e me) hv⟩

#print axioms alternating_rake_legal_burn
end AlternatingRake

-- VertexCountPart
namespace AlternatingRake

def rakeTeeth (p : Bool) (h : Nat) : Nat → List Pt
  | 0 => []
  | n+1 => (List.range' 1 h).map (fun d => (gateAt p n,d)) ++ rakeTeeth p h n

def rakeVertices (p : Bool) (h t : Nat) : List Pt :=
  (List.range (spineSize p t)).map (fun x => (x,0)) ++ rakeTeeth p h (t+1)

theorem mem_tooth_row (x h : Nat) (v : Pt) :
    v ∈ (List.range' 1 h).map (fun d => (x,d)) ↔
      v.1=x ∧ 1≤v.2 ∧ v.2≤h := by
  rcases v with ⟨a,b⟩
  simp only [List.mem_map, List.mem_range'_1, Prod.mk.injEq, Prod.fst, Prod.snd]
  constructor
  · rintro ⟨d,hd,rfl,rfl⟩
    omega
  · rintro ⟨rfl,hb,hbh⟩
    exact ⟨b,by omega,rfl,rfl⟩

theorem mem_rakeTeeth (p : Bool) (h n : Nat) (v : Pt) :
    v ∈ rakeTeeth p h n ↔ ∃ i<n, v.1=gateAt p i ∧ 1≤v.2 ∧ v.2≤h := by
  induction n with
  | zero => simp [rakeTeeth]
  | succ n ih =>
    rw [rakeTeeth,List.mem_append,mem_tooth_row,ih]
    constructor
    · rintro (row | ⟨i,hi,hv⟩)
      · exact ⟨n,by omega,row⟩
      · exact ⟨i,by omega,hv⟩
    · rintro ⟨i,hi,hv⟩
      by_cases e : i=n
      · exact Or.inl (e ▸ hv)
      · exact Or.inr ⟨i,by omega,hv⟩

theorem mem_spine_row (s : Nat) (v : Pt) :
    v ∈ (List.range s).map (fun x => (x,0)) ↔ v.1<s ∧ v.2=0 := by
  rcases v with ⟨a,b⟩
  simp only [List.mem_map,List.mem_range,Prod.mk.injEq,Prod.fst,Prod.snd]
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    exact ⟨hx,rfl⟩
  · rintro ⟨ha,rfl⟩
    exact ⟨a,ha,rfl,rfl⟩

theorem mem_rakeVertices (p : Bool) (h t : Nat) (v : Pt) :
    v ∈ rakeVertices p h t ↔ RakePoint (IsGate p) (gateAt p t) h v := by
  rw [rakeVertices,List.mem_append,mem_spine_row,mem_rakeTeeth]
  unfold RakePoint spineSize
  constructor
  · rintro (⟨hx,hd⟩ | ⟨i,hi,hx,_,hd⟩)
    · exact ⟨by omega,by omega,Or.inl hd⟩
    · refine ⟨?_,hd,Or.inr (hx.symm ▸ gateAt_isGate p i)⟩
      by_cases e : i=t
      · simp [hx,e]
      · have bound := gate_strict p i t (by omega)
        omega
  · rintro ⟨hx,hd,hz | hg⟩
    · exact Or.inl ⟨by omega,hz⟩
    · by_cases hz : v.2=0
      · exact Or.inl ⟨by omega,hz⟩
      · obtain ⟨i,hi,hv⟩ := gate_has_index p t v.1 hx hg
        exact Or.inr ⟨i,by omega,hv,by omega,hd⟩

private theorem nodup_map_injective {α β : Type} (f : α → β)
    (inj : ∀ a b, f a=f b → a=b) {l : List α} (nd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nd.2⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact nd.1 (inj b a he ▸ hb)

private theorem nodup_append_disj {α : Type} {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (sep : ∀ a, a∈l → a∉r) :
    (l++r).Nodup := by
  induction l with
  | nil => simpa using hr
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.cons_append,List.nodup_cons]
    refine ⟨?_,ih hl.2 (fun x hx => sep x (List.mem_cons_of_mem _ hx))⟩
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hl.1 hm
    · exact sep a (by simp) hm

theorem rakeTeeth_nodup (p : Bool) (h n : Nat) : (rakeTeeth p h n).Nodup := by
  induction n with
  | zero => simp [rakeTeeth]
  | succ n ih =>
    rw [rakeTeeth]
    apply nodup_append_disj
    · exact nodup_map_injective _ (fun _ _ e => congrArg Prod.snd e) List.nodup_range'
    · exact ih
    · intro v ha hb
      have hv := (mem_tooth_row (gateAt p n) h v).mp ha
      obtain ⟨i,hi,hx,_,_⟩ := (mem_rakeTeeth p h n v).mp hb
      have lt := gate_strict p i n hi
      omega

theorem rakeVertices_nodup (p : Bool) (h t : Nat) : (rakeVertices p h t).Nodup := by
  unfold rakeVertices
  apply nodup_append_disj
  · exact nodup_map_injective _ (fun _ _ e => congrArg Prod.fst e) List.nodup_range
  · exact rakeTeeth_nodup p h _
  · intro v hs ht
    have hz := ((mem_spine_row _ v).mp hs).2
    obtain ⟨_,_,_,hd,_⟩ := (mem_rakeTeeth p h _ v).mp ht
    omega

theorem rakeTeeth_length (p : Bool) (h n : Nat) : (rakeTeeth p h n).length=n*h := by
  induction n with
  | zero => simp [rakeTeeth]
  | succ n ih =>
    rw [rakeTeeth,List.length_append,List.length_map,List.length_range',ih,Nat.succ_mul]
    omega

theorem rakeVertices_length (p : Bool) (h t : Nat) :
    (rakeVertices p h t).length=rakeOrder p h t := by
  simp [rakeVertices,rakeOrder,rakeTeeth_length]

theorem alternating_rake_burn_by_vertex_count (p : Bool) (h t k : Nat)
    (budget : (rakeVertices p h t).length ≤ k*k) :
    LegalBurn (RakePoint (IsGate p) (gateAt p t) h) (RakeAdj p (gateAt p t) h) k := by
  exact alternating_rake_legal_burn p h t k (by simpa only [rakeVertices_length] using budget)

#print axioms mem_rakeVertices
#print axioms rakeVertices_nodup
#print axioms rakeVertices_length
#print axioms alternating_rake_burn_by_vertex_count
end AlternatingRake
