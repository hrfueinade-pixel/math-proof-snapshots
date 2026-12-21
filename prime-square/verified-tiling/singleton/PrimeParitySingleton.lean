import PrimeParityBoardFull

namespace ParityCenter
theorem projectionParity {τ : Type} (ts : List τ) (cells : τ → List Point)
    (value : τ → Int) (f : Form) (k : Int)
    (h : ∀ t ∈ ts, hits (fun z => line f k (asIntPoint z)) (cells t) % 2 =
      if value t=2*k then 1 else 0) :
    hits (fun z => line f k (asIntPoint z)) (ts.flatMap cells) % 2 =
      hits (fun a => decide (a=2*k)) (ts.map value) % 2 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have hr := ih (fun r hm => h r (by simp [hm]))
    simp only [List.flatMap_cons,List.map_cons,hits_append,hits]
    simp only [decide_eq_true_eq]
    omega

theorem rawMem (n : Nat) (j : Nat) (hj : j<n) : (j:Int)∈raw n :=
  List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
theorem rawNodup (n : Nat) : (raw n).Nodup := by
  unfold raw
  apply nodupMapInjective
  · intro a b h; exact Int.ofNat.inj h
  · exact List.nodup_range

theorem profileCovered {τ : Type} (ts : List τ) (cells : τ → List Point)
    (placement : τ → Placement) (proto : List IPoint) (c d : IPoint)
    (hproto : SplitCentered proto c d)
    (copies : ∀ t ∈ ts, ((cells t).map asIntPoint).Perm (proto.map (placement t).act))
    (n : Nat) (partition : (ts.flatMap cells).Perm (square n))
    (f : Form) (k : Int)
    (hb : hits (fun z => line f k (asIntPoint z)) (square n) % 2=1) :
    2*k ∈ ts.map (fun t => splitEval ((placement t).act c) ((placement t).actDouble d) f) := by
  let value := fun t => splitEval ((placement t).act c) ((placement t).actDouble d) f
  have ht (t : τ) (hm : t ∈ ts) :
      hits (fun z => line f k (asIntPoint z)) (cells t) % 2 = if value t=2*k then 1 else 0 := by
    have h := splitTransport proto c d (placement t) hproto f k
    rw [splitLineEval] at h
    rw [←hits_perm (line f k) (copies t hm),hits_map] at h
    simpa [value] using h
  have hp := projectionParity ts cells value f k ht
  rw [hits_perm _ partition,hb] at hp
  obtain ⟨a,ha,he⟩ := exists_hit (fun a : Int => decide (a=2*k)) (ts.map value) (by omega)
  simp only [decide_eq_true_eq] at he
  simpa [←he] using ha

theorem boardParityX (n j : Nat) (hj : j<n) (odd : n%2=1) :
    hits (fun z => line .X (j:Int) (asIntPoint z)) (square n) % 2=1 := by
  simp only [←Int.ofNat_eq_coe,line_nat_x,square_x n j hj,odd]
theorem square_y (n i : Nat) (hi : i<n) : hits (py i) (square n)=n := by
  have h := hits_rectangle_prod (List.range n) (List.range n)
    (fun _ => true) (fun y => decide (y=i))
  simp only [Bool.true_and,hits_const_true,List.length_range,hits_range_eq,hi,if_true,Nat.mul_one] at h
  exact h
theorem boardParityY (n j : Nat) (hj : j<n) (odd : n%2=1) :
    hits (fun z => line .Y (j:Int) (asIntPoint z)) (square n) % 2=1 := by
  simp only [←Int.ofNat_eq_coe,line_nat_y,square_y n j hj,odd]
theorem boardParityU (n j : Nat) (hj : j<n) :
    hits (fun z => line .U (2*(j:Int)) (asIntPoint z)) (square n) % 2=1 := by
  have e : (2*(j:Int))=((2*j:Nat):Int) := by omega
  rw [e]
  simp only [←Int.ofNat_eq_coe,line_nat_u,square_u_parity]
  split <;> omega
theorem boardParityV (n j : Nat) (hj : j<n) (odd : n%2=1) :
    hits (fun z => line .V (2*(j:Int)-((n:Int)-1)) (asIntPoint z)) (square n) % 2=1 := by
  have e : (fun z : Point => line .V (2*(j:Int)-((n:Int)-1)) (asIntPoint z)) =
      vInt (2*(j:Int)-((n:Int)-1)) := by
    funext z; simp [line,Form.eval,vInt,asIntPoint]
  rw [e,square_v_parity]
  split <;> omega

theorem sumEval {τ : Type} (ts : List τ) (placement : τ → Placement)
    (c d : IPoint) (f : Form) :
    zsum (ts.map (fun t => splitEval ((placement t).act c) ((placement t).actDouble d) f)) =
      (match f with
       | .X => (vecSum (ts.map (fun t => doubled ((placement t).act c)))).1
       | .Y => (vecSum (ts.map (fun t => doubled ((placement t).act c)))).2
       | .U => (vecSum (ts.map (fun t => (placement t).actDouble d))).1 +
               (vecSum (ts.map (fun t => (placement t).actDouble d))).2
       | .V => (vecSum (ts.map (fun t => (placement t).actDouble d))).1 -
               (vecSum (ts.map (fun t => (placement t).actDouble d))).2) := by
  cases f <;> induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons,zsum,vecSum,splitEval,doubled] at *; omega

theorem affineTwo (n : Nat) :
    zsum ((raw n).map (fun x => 2*x)) = (n:Int)*((n:Int)-1) := by
  have h := affineSum n 2 0
  simp only [Int.add_zero,Int.mul_zero] at h
  rw [h,rawSum]
theorem affineFour (n : Nat) :
    zsum ((raw n).map (fun x => 4*x)) = 2*((n:Int)*((n:Int)-1)) := by
  have h := affineSum n 4 0
  simp only [Int.add_zero,Int.mul_zero] at h
  rw [h]
  have h' := rawSum n
  omega
theorem affineFourShift (n : Nat) :
    zsum ((raw n).map (fun x => 4*x-2*((n:Int)-1))) = 0 := by
  have h := affineSum n 4 (- (2*((n:Int)-1)))
  simp only [←Int.sub_eq_add_neg] at h
  rw [h]
  have h' := rawSum n
  have he : (n:Int)*(2*((n:Int)-1))=2*((n:Int)*((n:Int)-1)) := by ac_rfl
  rw [Int.mul_neg,he]
  omega

/-- Actual partition forces the two center sums to coincide. -/
theorem partitionCenterSum {τ : Type}
    (n : Nat) (odd : n%2=1)
    (proto : List IPoint) (c d : IPoint) (hproto : SplitCentered proto c d)
    (tiles : List τ) (cells : τ → List Point) (placement : τ → Placement)
    (len : tiles.length=n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t ∈ tiles,
      ((cells t).map asIntPoint).Perm (proto.map (placement t).act)) :
    vecSum (tiles.map (fun t => doubled ((placement t).act c))) =
      vecSum (tiles.map (fun t => (placement t).actDouble d)) := by
  let value := fun f t => splitEval ((placement t).act c) ((placement t).actDouble d) f
  have covered (f : Form) (k : Int)
      (hb : hits (fun z => line f k (asIntPoint z)) (square n) % 2=1) :
      2*k ∈ tiles.map (value f) :=
    profileCovered tiles cells placement proto c d hproto copies n partition f k hb
  have pX : ((raw n).map (fun x => 2*x)).Perm (tiles.map (value .X)) := by
    apply permOfNodupCovered
    · exact nodupMapInjective _ _ (by intro a b h; omega) (rawNodup n)
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (show j ∈ (List.range n).map Int.ofNat from hj)
      exact covered .X (k:Int) (boardParityX n k (List.mem_range.mp hk) odd)
    · simp [raw,len]
  have pY : ((raw n).map (fun x => 2*x)).Perm (tiles.map (value .Y)) := by
    apply permOfNodupCovered
    · exact nodupMapInjective _ _ (by intro a b h; omega) (rawNodup n)
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (show j ∈ (List.range n).map Int.ofNat from hj)
      exact covered .Y (k:Int) (boardParityY n k (List.mem_range.mp hk) odd)
    · simp [raw,len]
  have pU : ((raw n).map (fun x => 4*x)).Perm (tiles.map (value .U)) := by
    apply permOfNodupCovered
    · exact nodupMapInjective _ _ (by intro a b h; omega) (rawNodup n)
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (show j ∈ (List.range n).map Int.ofNat from hj)
      have hh := covered .U (2*(k:Int)) (boardParityU n k (List.mem_range.mp hk))
      have he : 4*(k:Int)=2*(2*(k:Int)) := by omega
      simpa only [Int.ofNat_eq_coe,he] using hh
    · simp [raw,len]
  have pV : ((raw n).map (fun x => 4*x-2*((n:Int)-1))).Perm (tiles.map (value .V)) := by
    apply permOfNodupCovered
    · exact nodupMapInjective _ _ (by intro a b h; omega) (rawNodup n)
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (show j ∈ (List.range n).map Int.ofNat from hj)
      have hh := covered .V (2*(k:Int)-((n:Int)-1)) (boardParityV n k (List.mem_range.mp hk) odd)
      have he : 4*(k:Int)-2*((n:Int)-1)=2*(2*(k:Int)-((n:Int)-1)) := by omega
      simpa only [Int.ofNat_eq_coe,he] using hh
    · simp [raw,len]
  have hX := zsumPerm pX
  have hY := zsumPerm pY
  have hU := zsumPerm pU
  have hV := zsumPerm pV
  rw [affineTwo] at hX hY
  rw [affineFour] at hU
  rw [affineFourShift] at hV
  change _ = zsum (tiles.map (fun t => splitEval ((placement t).act c) ((placement t).actDouble d) .X)) at hX
  change _ = zsum (tiles.map (fun t => splitEval ((placement t).act c) ((placement t).actDouble d) .Y)) at hY
  change _ = zsum (tiles.map (fun t => splitEval ((placement t).act c) ((placement t).actDouble d) .U)) at hU
  change _ = zsum (tiles.map (fun t => splitEval ((placement t).act c) ((placement t).actDouble d) .V)) at hV
  simp only [sumEval] at hX hY hU hV
  apply Prod.ext <;> omega

theorem no_split_d4_tiling {τ : Type}
    (n : Nat) (hn : 1<n) (odd : n%2=1)
    (proto : List IPoint) (c d : IPoint) (hproto : SplitCentered proto c d)
    (tiles : List τ) (cells : τ → List Point) (placement : τ → Placement)
    (len : tiles.length = n)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t ∈ tiles,
      ((cells t).map asIntPoint).Perm (proto.map (placement t).act)) : False := by
  apply no_split_d4_tiling_with_equal_sums n hn odd proto c d hproto tiles cells placement len partition copies
  simp only [List.map_map,Function.comp_def]
  exact partitionCenterSum n odd proto c d hproto tiles cells placement len partition copies
#print axioms partitionCenterSum
#print axioms no_split_d4_tiling
end ParityCenter
