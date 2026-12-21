import Std.Tactic
namespace GridCrossing
abbrev P := Int × Int

def Adj (a b : P) : Prop :=
  (a.1+1=b.1 ∧ a.2=b.2) ∨ (b.1+1=a.1 ∧ a.2=b.2) ∨
  (a.1=b.1 ∧ a.2+1=b.2) ∨ (a.1=b.1 ∧ b.2+1=a.2)

inductive Walk : P → List P → P → Prop
  | nil (a : P) : Walk a [] a
  | cons {a b z : P} {l : List P} : Adj a b → Walk b l z → Walk a (b::l) z

def edgeSum (f : P→P→Nat) (a : P) : List P→Nat
  | [] => 0
  | b::l => f a b + edgeSum f b l

def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0
def cut (x : Int) (a : P) : Prop := a.1≤x
def region (x y : Int) (a : P) : Prop := a.1=x ∧ a.2<y
def crossX (x : Int) (a b : P) : Nat :=
  ind ((a.1≤x ∧ x<b.1) ∨ (b.1≤x ∧ x<a.1))
def ray (x y : Int) (a b : P) : Nat :=
  ind (((a.1≤x ∧ x<b.1) ∨ (b.1≤x ∧ x<a.1)) ∧ a.2<y)
def crossRegion (x y : Int) (a b : P) : Nat :=
  ind (((a.1=x ∧ a.2<y) ∧ ¬(b.1=x ∧ b.2<y)) ∨
       ((b.1=x ∧ b.2<y) ∧ ¬(a.1=x ∧ a.2<y)))

theorem walkParity (p : P→Bool) {a l z} (w : Walk a l z) :
    edgeSum (fun u v => ind (p u≠p v)) a l %2=ind (p a≠p z) := by
  induction w with
  | nil a => simp [edgeSum,ind]
  | @cons a b z l h w ih =>
    simp only [edgeSum]
    cases ha : p a <;> cases hb : p b <;> cases hz : p z <;>
      simp [ind,ha,hb,hz] at * <;> omega

theorem edgeSum_congr {a l z} (w : Walk a l z) (f g : P→P→Nat)
    (h : ∀ u∈a::l, ∀ v∈a::l, Adj u v → f u v=g u v) :
    edgeSum f a l=edgeSum g a l := by
  induction w with
  | nil => rfl
  | @cons a b z l ha w ih =>
    have he := h a (by simp) b (by simp) ha
    have hl := ih (fun u hu v hv hadj => h u (by simp [hu]) v (by simp [hv]) hadj)
    simp [edgeSum,he,hl]

theorem edgeSum_pair_mod {a l z} (w : Walk a l z) (f g r : P→P→Nat)
    (h : ∀ u∈a::l, ∀ v∈a::l, Adj u v → (f u v+g u v)%2=r u v%2) :
    (edgeSum f a l+edgeSum g a l)%2=edgeSum r a l%2 := by
  induction w with
  | nil => rfl
  | @cons a b z l ha w ih =>
    have he := h a (by simp) b (by simp) ha
    have hl := ih (fun u hu v hv hadj => h u (by simp [hu]) v (by simp [hv]) hadj)
    simp only [edgeSum]
    omega

theorem crossX_eq (x : Int) (a b : P) :
    crossX x a b=ind (decide (a.1≤x)≠decide (b.1≤x)) := by
  unfold crossX ind
  by_cases ha : a.1≤x <;> by_cases hb : b.1≤x <;> simp [ha,hb] <;> omega

theorem crossRegion_eq (x y : Int) (a b : P) :
    crossRegion x y a b=ind (decide (a.1=x ∧ a.2<y)≠decide (b.1=x ∧ b.2<y)) := by
  unfold crossRegion ind
  by_cases ha : a.1=x ∧ a.2<y <;> by_cases hb : b.1=x ∧ b.2<y <;> simp [ha,hb]

theorem crossX_parity {a l z} (w : Walk a l z) (x : Int)
    (ha : a.1≤x) (hz : x<z.1) :
    edgeSum (crossX x) a l%2=1 := by
  have he := edgeSum_congr w (crossX x) (fun u v => ind (decide (u.1≤x)≠decide (v.1≤x)))
    (fun u _ v _ _ => crossX_eq x u v)
  rw [he,walkParity (fun u => decide (u.1≤x)) w]
  simp [ind,ha,show ¬z.1≤x by omega]

theorem crossRegion_parity {a l z} (w : Walk a l z) (x y : Int)
    (ha : a.1≠x) (hz : z.1≠x) :
    edgeSum (crossRegion x y) a l%2=0 := by
  have he := edgeSum_congr w (crossRegion x y)
    (fun u v => ind (decide (u.1=x ∧ u.2<y)≠decide (v.1=x ∧ v.2<y)))
    (fun u _ v _ _ => crossRegion_eq x y u v)
  rw [he,walkParity (fun u => decide (u.1=x ∧ u.2<y)) w]
  simp [ind,ha,hz]

/-- Moving the vertical ray up one lattice cell changes no crossing count
when the starting vertical lattice vertex avoids both horizontal-edge ends. -/
theorem ray_up (x y : Int) (a b : P) (h : Adj a b)
    (ha : a≠(x,y)) (hb : b≠(x,y)) :
    ray x y a b=ray x (y+1) a b := by
  have hna : ¬(a.1=x ∧ a.2=y) := by
    intro hc
    exact ha (Prod.ext hc.1 hc.2)
  have hnb : ¬(b.1=x ∧ b.2=y) := by
    intro hc
    exact hb (Prod.ext hc.1 hc.2)
  unfold ray ind Adj at *
  split <;> split <;> omega

/-- Two neighboring rays differ mod2 by crossing the thin vertical strip
between them. A vertical edge at its horizontal cutoff is impossible because
it would use the forbidden vertex (x+1,y). -/
theorem ray_right (x y : Int) (a b : P) (h : Adj a b)
    (ha : a≠(x+1,y)) (hb : b≠(x+1,y)) :
    (ray x y a b+ray (x+1) y a b)%2=crossRegion (x+1) y a b%2 := by
  have hna : ¬(a.1=x+1 ∧ a.2=y) := by
    intro hc
    exact ha (Prod.ext hc.1 hc.2)
  have hnb : ¬(b.1=x+1 ∧ b.2=y) := by
    intro hc
    exact hb (Prod.ext hc.1 hc.2)
  unfold ray crossRegion ind Adj at *
  split <;> split <;> split <;> omega

theorem ray_bottom (x : Int) (a b : P) (ha : 0≤a.2) :
    ray x 0 a b=0 := by
  unfold ray ind
  split <;> omega

theorem ray_top (x ymax : Int) (a b : P) (h : Adj a b)
    (ha : a.2≤ymax) (hb : b.2≤ymax)
    (hna : a≠(x,ymax)) (hnb : b≠(x,ymax)) :
    ray x ymax a b=crossX x a b := by
  have hna' : ¬(a.1=x ∧ a.2=ymax) := by
    intro hc
    exact hna (Prod.ext hc.1 hc.2)
  have hnb' : ¬(b.1=x ∧ b.2=ymax) := by
    intro hc
    exact hnb (Prod.ext hc.1 hc.2)
  unfold ray crossX ind Adj at *
  split <;> split <;> omega

theorem ray_step {a l z} (w : Walk a l z) (W : Int)
    (ha : a.1 = -1) (hz : z.1=W)
    (u v : P) (h : Adj u v)
    (bu : 0≤u.1 ∧ u.1<W) (bv : 0≤v.1 ∧ v.1<W)
    (du : ∀ p∈a::l, p≠u) (dv : ∀ p∈a::l, p≠v) :
    edgeSum (ray u.1 u.2) a l%2=edgeSum (ray v.1 v.2) a l%2 := by
  rcases u with ⟨ux,uy⟩
  rcases v with ⟨vx,vy⟩
  simp only [Adj,Prod.fst,Prod.snd] at h bu bv ⊢
  rcases h with h|h|h|h
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst vy
    have hmod := edgeSum_pair_mod w (ray ux uy) (ray (ux+1) uy) (crossRegion (ux+1) uy)
      (fun p hp q hq adj => ray_right ux uy p q adj (dv p hp) (dv q hq))
    have hzero := crossRegion_parity w (ux+1) uy (by omega) (by omega)
    rw [hzero] at hmod
    omega
  · rcases h with ⟨hx,hy⟩
    subst ux
    subst vy
    have hmod := edgeSum_pair_mod w (ray vx uy) (ray (vx+1) uy) (crossRegion (vx+1) uy)
      (fun p hp q hq adj => ray_right vx uy p q adj (du p hp) (du q hq))
    have hzero := crossRegion_parity w (vx+1) uy (by omega) (by omega)
    rw [hzero] at hmod
    omega
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst vy
    have he := edgeSum_congr w (ray ux uy) (ray ux (uy+1))
      (fun p hp q hq adj => ray_up ux uy p q adj (du p hp) (du q hq))
    rw [he]
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst uy
    have he := edgeSum_congr w (ray ux vy) (ray ux (vy+1))
      (fun p hp q hq adj => ray_up ux vy p q adj (dv p hp) (dv q hq))
    rw [he]

theorem walk_const {a l z} (w : Walk a l z) (f : P→Nat)
    (h : ∀ u∈a::l, ∀ v∈a::l, Adj u v → f u=f v) : f a=f z := by
  induction w with
  | nil => rfl
  | @cons a b z l ha w ih =>
    have hb := h a (by simp) b (by simp) ha
    exact hb.trans (ih (fun u hu v hv hvv => h u (by simp [hu]) v (by simp [hv]) hvv))

theorem terminal_mem {a l z} (w : Walk a l z) : z∈a::l := by
  induction w with
  | nil => simp
  | @cons a b z l h w ih => exact List.mem_cons_of_mem a ih

theorem walk_append {a l b r z} (ha : Walk a l b) (hb : Walk b r z) :
    Walk a (l++r) z := by
  induction ha with
  | nil => simpa using hb
  | cons h w ih => exact Walk.cons h (ih hb)

/-- Discrete crossing theorem for a path extended one step left and right.
A vertical walk from bottom to top inside the board cannot avoid it.
Proof by parity of horizontal crossings of rays, not a topological axiom. -/
theorem extended_crossing {a l z u r v : _} (W H : Int)
    (hw : Walk a l z) (vw : Walk u r v)
    (ha : a.1 = -1) (hz : z.1=W)
    (hu : u.2=0) (hv : v.2=H-1)
    (bh : ∀ p∈a::l, 0≤p.2 ∧ p.2<H)
    (bv : ∀ p∈u::r, 0≤p.1 ∧ p.1<W)
    (disj : ∀ p∈a::l, ∀ q∈u::r, p≠q) : False := by
  have hsum := walk_const vw (fun q => edgeSum (ray q.1 q.2) a l%2)
    (fun p hp q hq adj => ray_step hw W ha hz p q adj (bv p hp) (bv q hq)
      (fun c hc => disj c hc p hp) (fun c hc => disj c hc q hq))
  have hb := edgeSum_congr hw (ray u.1 u.2) (fun _ _ => 0)
    (fun p hp q _ _ => by rw [hu]; exact ray_bottom u.1 p q (bh p hp).1)
  have hm (p : P) (l : List P) : edgeSum (fun _ _ => 0) p l=0 := by
    induction l generalizing p with
    | nil => rfl
    | cons a l ih => simp [edgeSum,ih]
  have hvm := terminal_mem vw
  have htop := edgeSum_congr hw (ray v.1 v.2) (crossX v.1)
    (fun p hp q hq adj => by
      have hp' : p.2≤v.2 := by have h := bh p hp; omega
      have hq' : q.2≤v.2 := by have h := bh q hq; omega
      exact ray_top v.1 v.2 p q adj hp' hq'
        (by simpa using disj p hp v hvm) (by simpa using disj q hq v hvm))
  have h1 := crossX_parity hw v.1 (by have h := bv v hvm; omega)
    (by have h := bv v hvm; omega)
  simp only at hsum
  rw [hb,hm,htop,h1] at hsum
  omega

theorem grid_crossing {a l z u r v : _} (W H : Int)
    (hw : Walk a l z) (vw : Walk u r v)
    (ha : a.1=0) (hz : z.1=W-1)
    (hu : u.2=0) (hv : v.2=H-1)
    (bh : ∀ p∈a::l, 0≤p.2 ∧ p.2<H)
    (bv : ∀ p∈u::r, 0≤p.1 ∧ p.1<W)
    (disj : ∀ p∈a::l, ∀ q∈u::r, p≠q) : False := by
  let A : P := (-1,a.2)
  let Z : P := (W,z.2)
  have haStep : Adj A a := by left; simp [A,ha]
  have hzStep : Adj z Z := by left; simp [Z,hz]
  have hr : Walk z [Z] Z := Walk.cons hzStep (Walk.nil Z)
  have he := Walk.cons haStep (walk_append hw hr)
  apply extended_crossing W H he vw rfl rfl hu hv
  · intro p hp
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|hp|rfl
    · exact bh a (by simp)
    · exact bh p (by simp)
    · exact bh p (by simp [hp])
    · exact bh z (terminal_mem hw)
  · exact bv
  · intro p hp q hq
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|hp|rfl
    · intro heq
      have h := bv q hq
      have heq' := congrArg Prod.fst heq
      simp [A] at heq'
      omega
    · exact disj p (by simp) q hq
    · exact disj p (by simp [hp]) q hq
    · intro heq
      have h := bv q hq
      have heq' := congrArg Prod.fst heq
      simp [Z] at heq'
      omega

theorem ray_step_general {a l z} (w : Walk a l z) (L R : Int)
    (ha : a.1 < L) (hz : R < z.1)
    (u v : P) (h : Adj u v)
    (bu : L≤u.1 ∧ u.1≤R) (bv : L≤v.1 ∧ v.1≤R)
    (du : ∀ p∈a::l, p≠u) (dv : ∀ p∈a::l, p≠v) :
    edgeSum (ray u.1 u.2) a l%2=edgeSum (ray v.1 v.2) a l%2 := by
  rcases u with ⟨ux,uy⟩
  rcases v with ⟨vx,vy⟩
  simp only [Adj,Prod.fst,Prod.snd] at h bu bv ⊢
  rcases h with h|h|h|h
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst vy
    have hmod := edgeSum_pair_mod w (ray ux uy) (ray (ux+1) uy) (crossRegion (ux+1) uy)
      (fun p hp q hq adj => ray_right ux uy p q adj (dv p hp) (dv q hq))
    have hzero := crossRegion_parity w (ux+1) uy (by omega) (by omega)
    rw [hzero] at hmod
    omega
  · rcases h with ⟨hx,hy⟩
    subst ux
    subst vy
    have hmod := edgeSum_pair_mod w (ray vx uy) (ray (vx+1) uy) (crossRegion (vx+1) uy)
      (fun p hp q hq adj => ray_right vx uy p q adj (du p hp) (du q hq))
    have hzero := crossRegion_parity w (vx+1) uy (by omega) (by omega)
    rw [hzero] at hmod
    omega
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst vy
    have he := edgeSum_congr w (ray ux uy) (ray ux (uy+1))
      (fun p hp q hq adj => ray_up ux uy p q adj (du p hp) (du q hq))
    rw [he]
  · rcases h with ⟨hx,hy⟩
    subst vx
    subst uy
    have he := edgeSum_congr w (ray ux vy) (ray ux (vy+1))
      (fun p hp q hq adj => ray_up ux vy p q adj (dv p hp) (dv q hq))
    rw [he]

theorem extended_crossing_general {a l z u r v : _} (L R : Int)
    (hw : Walk a l z) (vw : Walk u r v)
    (ha : a.1 < L) (hz : R < z.1)
    (bh : ∀ p∈a::l, u.2≤p.2 ∧ p.2≤v.2)
    (bv : ∀ p∈u::r, L≤p.1 ∧ p.1≤R)
    (disj : ∀ p∈a::l, ∀ q∈u::r, p≠q) : False := by
  have hsum := walk_const vw (fun q => edgeSum (ray q.1 q.2) a l%2)
    (fun p hp q hq adj => ray_step_general hw L R ha hz p q adj (bv p hp) (bv q hq)
      (fun c hc => disj c hc p hp) (fun c hc => disj c hc q hq))
  have hb := edgeSum_congr hw (ray u.1 u.2) (fun _ _ => 0)
    (fun p hp q _ _ => by change ray u.1 u.2 p q = 0; unfold ray ind; have h := (bh p hp).1; split <;> omega)
  have hm (p : P) (l : List P) : edgeSum (fun _ _ => 0) p l=0 := by
    induction l generalizing p with
    | nil => rfl
    | cons a l ih => simp [edgeSum,ih]
  have hvm := terminal_mem vw
  have htop := edgeSum_congr hw (ray v.1 v.2) (crossX v.1)
    (fun p hp q hq adj => by
      have hp' : p.2≤v.2 := by have h := bh p hp; omega
      have hq' : q.2≤v.2 := by have h := bh q hq; omega
      exact ray_top v.1 v.2 p q adj hp' hq'
        (by simpa using disj p hp v hvm) (by simpa using disj q hq v hvm))
  have h1 := crossX_parity hw v.1 (by have h := bv v hvm; omega)
    (by have h := bv v hvm; omega)
  simp only at hsum
  rw [hb,hm,htop,h1] at hsum
  omega

theorem band_crossing {a l z u r v : _} (L R : Int)
    (hw : Walk a l z) (vw : Walk u r v)
    (ha : a.1≤L) (hz : R≤z.1)
    (bh : ∀ p∈a::l, u.2≤p.2 ∧ p.2≤v.2)
    (bv : ∀ p∈u::r, L≤p.1 ∧ p.1≤R)
    (disj : ∀ p∈a::l, ∀ q∈u::r, p≠q) : False := by
  let A : P := (a.1-1,a.2)
  let Z : P := (z.1+1,z.2)
  have haStep : Adj A a := by left; simp [A]
  have hzStep : Adj z Z := by left; simp [Z]
  have hr : Walk z [Z] Z := Walk.cons hzStep (Walk.nil Z)
  have he := Walk.cons haStep (walk_append hw hr)
  apply extended_crossing_general L R he vw (by dsimp [A]; omega) (by dsimp [Z]; omega)
  · intro p hp
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|hp|rfl
    · exact bh a (by simp)
    · exact bh p (by simp)
    · exact bh p (by simp [hp])
    · exact bh z (terminal_mem hw)
  · exact bv
  · intro p hp q hq
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|hp|rfl
    · intro heq
      have h := bv q hq
      have heq' := congrArg Prod.fst heq
      simp [A] at heq'
      omega
    · exact disj p (by simp) q hq
    · exact disj p (by simp [hp]) q hq
    · intro heq
      have h := bv q hq
      have heq' := congrArg Prod.fst heq
      simp [Z] at heq'
      omega

#print axioms band_crossing
#print axioms ray_right
#print axioms extended_crossing
#print axioms grid_crossing
end GridCrossing
