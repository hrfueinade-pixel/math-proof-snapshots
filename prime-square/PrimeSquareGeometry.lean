
import Lean
namespace PrimeSquareGeometry
abbrev Cell := Int × Int
def Adj (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

inductive Reach (T : Cell → Prop) : Cell → Cell → Prop
  | nil (v : Cell) : T v → Reach T v v
  | step {a b c : Cell} : Reach T a b → T c → Adj b c → Reach T a c

def Connected (T : Cell → Prop) : Prop :=
  ∀ a b, T a → T b → Reach T a b

theorem all_y_equal {T : Cell → Prop}
    (inj : ∀ a b, T a → T b → a.1 = b.1 → a=b)
    {a b : Cell} (r : Reach T a b) : a.2 = b.2 := by
  have mem : ∀ a b, Reach T a b → T b := by
    intro a b r
    cases r with
    | nil ha => exact ha
    | step _ hc _ => exact hc
  induction r with
  | nil => rfl
  | @step b c rr hc he ih =>
    apply ih.trans
    rcases he with h | h
    · exact congrArg Prod.snd (inj b c (mem a b rr) hc h.1)
    · exact h.1

theorem uniform_x_bar {T : Cell → Prop}
    (con : Connected T)
    (inj : ∀ a b, T a → T b → a.1 = b.1 → a=b)
    (nonempty : ∃ a, T a) (lo hi : Int)
    (profile : ∀ x : Int, (∃ y : Int, T (x,y)) ↔ lo ≤ x ∧ x < hi) :
    ∃ y0 : Int, ∀ v : Cell, T v ↔ lo ≤ v.1 ∧ v.1 < hi ∧ v.2 = y0 := by
  obtain ⟨a, ha⟩ := nonempty
  refine ⟨a.2, ?_⟩
  rintro ⟨x,y⟩
  constructor
  · intro hv
    obtain ⟨hx1,hx2⟩ := (profile x).mp ⟨y,hv⟩
    exact ⟨hx1,hx2,all_y_equal inj (con (x,y) a hv ha)⟩
  · rintro ⟨hx1,hx2,rfl⟩
    obtain ⟨z,hz⟩ := (profile x).mpr ⟨hx1,hx2⟩
    have eq : z=a.2 := all_y_equal inj (con (x,z) a hz ha)
    simpa only [eq] using hz

#print axioms uniform_x_bar
end PrimeSquareGeometry


namespace PrimeSquareGeometry

theorem x_step_close {a b : Cell} (h : Adj a b) :
    a.1 ≤ b.1 + 1 ∧ b.1 ≤ a.1 + 1 := by
  rcases h with ⟨hx,_⟩ | ⟨_,hx|hx⟩ <;> omega

theorem x_seen_between {T : Cell → Prop} {a b : Cell}
    (r : Reach T a b) (target : Int)
    (h1 : a.1 ≤ target) (h2 : target ≤ b.1) :
    ∃ y, T (target,y) := by
  induction r with
  | nil ha =>
    have eq : a.1 = target := by omega
    exact ⟨a.2, by simpa only [←eq] using ha⟩
  | @step b c rr hc he ih =>
    by_cases hb : target ≤ b.1
    · exact ih hb
    · have hu := (x_step_close he).2
      have eq : c.1 = target := by omega
      exact ⟨c.2, by simpa only [←eq] using hc⟩

end PrimeSquareGeometry
#print axioms PrimeSquareGeometry.x_seen_between


namespace PrimeSquareGeometry

def level (a : Cell) : Int := a.1+a.2
def Forward (a b : Cell) : Prop :=
  (a.1+1=b.1 ∧ a.2=b.2) ∨ (a.1=b.1 ∧ a.2+1=b.2)

theorem mem_end {T : Cell → Prop} {a b : Cell} (r : Reach T a b) : T b := by
  cases r with
  | nil h => exact h
  | step _ h _ => exact h

theorem level_close {a b : Cell} (h : Adj a b) :
    level a ≤ level b+1 ∧ level b ≤ level a+1 := by
  unfold level
  rcases h with ⟨hx,hy|hy⟩ | ⟨hy,hx|hx⟩ <;> omega

theorem adj_forward {a b : Cell} (h : Adj a b) (hlev : level a + 1 = level b) :
    Forward a b := by
  unfold level at hlev
  rcases h with ⟨hx,hy|hy⟩ | ⟨hy,hx|hx⟩
  · exact Or.inr ⟨hx,hy⟩
  · omega
  · exact Or.inl ⟨hx,hy⟩
  · omega

theorem cross_level {T : Cell → Prop} {a b : Cell}
    (r : Reach T a b) (k : Int)
    (h1 : level a ≤ k) (h2 : k+1 ≤ level b) :
    ∃ u v, T u ∧ T v ∧ level u=k ∧ level v=k+1 ∧ Forward u v := by
  induction r with
  | nil => omega
  | @step b c rr hc he ih =>
    by_cases hb : k+1 ≤ level b
    · exact ih hb
    · have hu := (level_close he).2
      have hbk : level b = k := by omega
      have hck : level c = k+1 := by omega
      exact ⟨b,c,mem_end rr,hc,hbk,hck,adj_forward he (by omega)⟩

theorem consecutive_diagonals_forward {T : Cell → Prop} (con : Connected T)
    (inj : ∀ a b, T a → T b → level a=level b → a=b)
    {a b : Cell} (ha : T a) (hb : T b) (h : level a+1=level b) :
    Forward a b := by
  obtain ⟨u,v,hu,hv,huL,hvL,hf⟩ :=
    cross_level (con a b ha hb) (level a) (Int.le_refl _) (by omega)
  have eu := inj u a hu ha huL
  have ev := inj v b hv hb (hvL.trans h)
  simpa only [eu,ev] using hf

end PrimeSquareGeometry
#print axioms PrimeSquareGeometry.consecutive_diagonals_forward


namespace PrimeSquareGeometry
theorem ordered_monotone_path {T : Cell → Prop} (con : Connected T)
    (inj : ∀ a b, T a → T b → level a=level b → a=b)
    (lo hi : Int)
    (profile : ∀ k, (∃ v, T v ∧ level v=k) ↔ lo ≤ k ∧ k < hi) :
    ∃ f : Int → Cell,
      (∀ k, lo ≤ k → k < hi → T (f k) ∧ level (f k)=k) ∧
      (∀ k, lo ≤ k → k+1 < hi → Forward (f k) (f (k+1))) ∧
      (∀ v, T v → f (level v) = v) := by
  classical
  let f : Int → Cell := fun k =>
    if h : lo ≤ k ∧ k < hi then Classical.choose ((profile k).mpr h) else (0,0)
  have ok (k : Int) (ha : lo ≤ k) (hb : k < hi) : T (f k) ∧ level (f k)=k := by
    unfold f
    rw [dif_pos (And.intro ha hb)]
    exact Classical.choose_spec ((profile k).mpr ⟨ha,hb⟩)
  refine ⟨f,ok,?_,?_⟩
  · intro k hk hl
    have h0 := ok k hk (by omega)
    have h1 := ok (k+1) (by omega) hl
    exact consecutive_diagonals_forward con inj h0.1 h1.1 (by rw [h0.2,h1.2])
  · intro v hv
    obtain ⟨h1,h2⟩ := (profile (level v)).mp ⟨v,hv,rfl⟩
    obtain ⟨vv,ll⟩ := ok (level v) h1 h2
    exact inj _ _ vv hv ll
end PrimeSquareGeometry
#print axioms PrimeSquareGeometry.ordered_monotone_path


