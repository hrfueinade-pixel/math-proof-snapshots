import Init
import Std.Tactic
namespace ParityCenter

abbrev Point := Nat × Nat

def hits (p : α → Bool) : List α → Nat
  | [] => 0
  | a::l => (if p a then 1 else 0) + hits p l

theorem hits_append (p : α → Bool) (l r : List α) :
    hits p (l ++ r) = hits p l + hits p r := by
  induction l with
  | nil => simp [hits]
  | cons a l ih => simp [hits, ih, Nat.add_assoc]

theorem hits_pos_of_mem (p : α → Bool) (l : List α) (a : α)
    (ha : a ∈ l) (pa : p a = true) : 0 < hits p l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp [hits, pa]; omega
    · have h := ih ha
      simp only [hits]
      omega

theorem exists_hit (p : α → Bool) (l : List α)
    (h : 0 < hits p l) : ∃ a ∈ l, p a = true := by
  induction l with
  | nil => simp [hits] at h
  | cons a l ih =>
    by_cases pa : p a = true
    · exact ⟨a, by simp, pa⟩
    · have ht : 0 < hits p l := by simpa [hits, pa] using h
      obtain ⟨b,hb,pb⟩ := ih ht
      exact ⟨b, by simp [hb], pb⟩

theorem hits_one_unique (p : α → Bool) (l : List α) (a b : α)
    (ha : a ∈ l) (hb : b ∈ l) (pa : p a = true) (pb : p b = true)
    (h : hits p l = 1) : a = b := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · have hh := hits_pos_of_mem p l b hb pb
      simp [hits, pa] at h
      omega
    · have hh := hits_pos_of_mem p l a ha pa
      simp [hits, pb] at h
      omega
    · have hh := hits_pos_of_mem p l a ha pa
      have h1 : hits p l = 1 := by
        simp only [hits] at h
        omega
      exact ih ha hb h1

def px (i : Nat) (c : Point) : Bool := decide (c.1 = i)
def pu (i : Nat) (c : Point) : Bool := decide (c.1 + c.2 = i)
def pv (i : Nat) (c : Point) : Bool := decide (c.1 = c.2 + i)

def xsum (cs : List Point) : Nat → Nat
  | 0 => 0
  | n+1 => xsum cs n + hits (px n) cs

theorem xsum_nil (n : Nat) : xsum [] n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xsum, hits, ih]

theorem xsum_cons (c : Point) (cs : List Point) (n : Nat) :
    xsum (c::cs) n = xsum cs n + (if c.1 < n then 1 else 0) := by
  induction n with
  | zero => simp [xsum]
  | succ n ih =>
    simp only [xsum, hits, ih, px, decide_eq_true_eq]
    split <;> split <;> split <;> omega

theorem xsum_le_length (cs : List Point) (n : Nat) :
    xsum cs n ≤ cs.length := by
  induction cs with
  | nil => simp [xsum_nil]
  | cons c cs ih =>
    rw [xsum_cons]
    simp only [List.length_cons]
    split <;> omega

theorem xsum_ge (cs : List Point) (n : Nat)
    (h : ∀ i < n, 0 < hits (px i) cs) : n ≤ xsum cs n := by
  induction n with
  | zero => simp [xsum]
  | succ n ih =>
    have hl := ih (fun i hi => h i (by omega))
    have hh := h n (by omega)
    simp only [xsum]
    omega

theorem center_obstruction (n : Nat) (hn : 1 < n) (cs : List Point)
    (len : cs.length = n)
    (bounds : ∀ c ∈ cs, c.1 < n ∧ c.2 < n)
    (hx : ∀ i < n, 0 < hits (px i) cs)
    (hu : 0 < hits (pu (2*(n-1))) cs)
    (hv : 0 < hits (pv (n-1)) cs) : False := by
  obtain ⟨a,ha,pa⟩ := exists_hit _ _ hu
  obtain ⟨b,hb,pb⟩ := exists_hit _ _ hv
  have ba := bounds a ha
  have bb := bounds b hb
  simp only [pu, pv, decide_eq_true_eq] at pa pb
  have ax : a.1 = n-1 := by omega
  have ay : a.2 = n-1 := by omega
  have bx : b.1 = n-1 := by omega
  have byy : b.2 = 0 := by omega
  have s := xsum_le_length cs n
  rw [len] at s
  have hpre := xsum_ge cs (n-1) (fun i hi => hx i (by omega))
  have he : n = (n-1)+1 := by omega
  rw [he, xsum] at s
  have hpos := hx (n-1) (by omega)
  have hcount : hits (px (n-1)) cs = 1 := by omega
  have eq := hits_one_unique _ _ a b ha hb
    (by simp [px, ax]) (by simp [px, bx]) hcount
  have ey := congrArg Prod.snd eq
  omega

theorem parity_flatMap (tiles : List τ) (cells : τ → List Point)
    (center : τ → Point) (p : Point → Bool)
    (h : ∀ t ∈ tiles, hits p (cells t) % 2 = if p (center t) then 1 else 0) :
    hits p (tiles.flatMap cells) % 2 = hits p (tiles.map center) % 2 := by
  induction tiles with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have hs := ih (fun a ha => h a (by simp [ha]))
    simp only [List.flatMap_cons, List.map_cons, hits_append, hits]
    omega

/-- The partition condition is exact equality of all Boolean-predicate counts.
The three board projection hypotheses are the odd-board axis and extreme diagonal parities.
The tile hypotheses hold for every actual oriented tile. No D4 invariance or geometry
is assumed inside the theorem; those are the external bridges. -/
theorem no_aligned_partition (n : Nat) (hn : 1 < n)
    (tiles : List τ) (cells : τ → List Point) (center : τ → Point)
    (board : List Point)
    (len : tiles.length = n)
    (bounds : ∀ t ∈ tiles, (center t).1 < n ∧ (center t).2 < n)
    (partition : ∀ p : Point → Bool, hits p (tiles.flatMap cells) = hits p board)
    (boardX : ∀ i < n, hits (px i) board % 2 = 1)
    (boardU : hits (pu (2*(n-1))) board % 2 = 1)
    (boardV : hits (pv (n-1)) board % 2 = 1)
    (alignX : ∀ i t, t ∈ tiles →
      hits (px i) (cells t) % 2 = if px i (center t) then 1 else 0)
    (alignU : ∀ t ∈ tiles,
      hits (pu (2*(n-1))) (cells t) % 2 =
        if pu (2*(n-1)) (center t) then 1 else 0)
    (alignV : ∀ t ∈ tiles,
      hits (pv (n-1)) (cells t) % 2 =
        if pv (n-1) (center t) then 1 else 0) : False := by
  apply center_obstruction n hn (tiles.map center)
  · simpa using len
  · intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    exact bounds t ht
  · intro i hi
    have h := parity_flatMap tiles cells center (px i) (alignX i)
    rw [partition, boardX i hi] at h
    omega
  · have h := parity_flatMap tiles cells center _ alignU
    rw [partition, boardU] at h
    omega
  · have h := parity_flatMap tiles cells center _ alignV
    rw [partition, boardV] at h
    omega

#print axioms no_aligned_partition
end ParityCenter

