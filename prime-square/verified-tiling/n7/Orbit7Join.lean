import Orbit7Chunk0
import Orbit7Chunk1
import Orbit7Chunk2
import Orbit7Chunk3
import Orbit7Chunk4
import Orbit7Chunk5
import Orbit7Chunk6
import Orbit7Chunk7
import Orbit7Chunk8
open RowParity FiniteCover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace FiniteOrbit
theorem board7_nodup : (iboard 7).Nodup := by decide
theorem shapes7_eq : shapesAdj 7 = [[(4,2),(3,2),(2,2),(1,2),(0,0),(0,1),(0,2)],[(4,2),(3,2),(2,2),(1,1),(1,2),(0,0),(0,1)],[(4,2),(3,2),(2,2),(1,0),(1,1),(1,2),(0,2)],[(4,2),(3,2),(2,2),(1,0),(1,1),(1,2),(0,1)],[(4,2),(3,2),(2,2),(1,0),(1,1),(1,2),(0,0)],[(4,2),(3,2),(2,1),(2,2),(1,1),(0,0),(0,1)],[(4,2),(3,2),(2,1),(2,2),(1,0),(1,1),(0,1)],[(4,2),(3,2),(2,1),(2,2),(1,0),(1,1),(0,0)],[(4,2),(3,2),(2,0),(2,1),(2,2),(1,2),(0,2)],[(4,2),(3,2),(2,0),(2,1),(2,2),(1,1),(0,1)],[(4,2),(3,2),(2,0),(2,1),(2,2),(1,0),(0,0)],[(4,2),(3,1),(3,2),(2,1),(1,1),(0,0),(0,1)],[(4,2),(3,1),(3,2),(2,1),(1,0),(1,1),(0,1)],[(4,2),(3,1),(3,2),(2,1),(1,0),(1,1),(0,0)],[(4,2),(3,1),(3,2),(2,0),(2,1),(1,1),(0,1)],[(4,2),(3,1),(3,2),(2,0),(2,1),(1,0),(0,0)],[(4,2),(3,0),(3,1),(3,2),(2,2),(1,2),(0,2)],[(4,2),(3,0),(3,1),(3,2),(2,1),(1,1),(0,1)],[(4,2),(3,0),(3,1),(3,2),(2,0),(1,0),(0,0)],[(4,1),(3,1),(2,1),(1,1),(0,0),(0,1),(0,2)],[(4,1),(3,1),(2,1),(1,1),(1,2),(0,0),(0,1)],[(4,1),(3,1),(2,1),(1,0),(1,1),(0,1),(0,2)],[(4,1),(3,1),(2,1),(1,0),(1,1),(0,0),(0,1)],[(4,1),(3,1),(2,1),(1,0),(1,1),(1,2),(0,2)],[(4,1),(3,1),(2,1),(1,0),(1,1),(1,2),(0,1)],[(4,1),(3,1),(2,1),(1,0),(1,1),(1,2),(0,0)],[(4,1),(3,1),(2,1),(2,2),(1,1),(0,0),(0,1)],[(4,1),(3,1),(2,1),(2,2),(1,0),(1,1),(0,1)],[(4,1),(3,1),(2,1),(2,2),(1,0),(1,1),(0,0)],[(4,1),(3,1),(2,0),(2,1),(1,1),(0,1),(0,2)],[(4,1),(3,1),(2,0),(2,1),(1,1),(0,0),(0,1)],[(4,1),(3,1),(2,0),(2,1),(1,1),(1,2),(0,2)],[(4,1),(3,1),(2,0),(2,1),(1,1),(1,2),(0,1)],[(4,1),(3,1),(2,0),(2,1),(1,0),(0,0),(0,1)],[(4,1),(3,1),(2,0),(2,1),(1,0),(1,1),(0,1)],[(4,1),(3,1),(2,0),(2,1),(1,0),(1,1),(0,0)],[(4,1),(3,1),(2,0),(2,1),(2,2),(1,2),(0,2)],[(4,1),(3,1),(2,0),(2,1),(2,2),(1,1),(0,1)],[(4,1),(3,1),(2,0),(2,1),(2,2),(1,0),(0,0)],[(4,1),(3,1),(3,2),(2,1),(1,1),(0,0),(0,1)],[(4,1),(3,1),(3,2),(2,1),(1,0),(1,1),(0,1)],[(4,1),(3,1),(3,2),(2,1),(1,0),(1,1),(0,0)],[(4,1),(3,1),(3,2),(2,0),(2,1),(1,1),(0,1)],[(4,1),(3,1),(3,2),(2,0),(2,1),(1,0),(0,0)],[(4,1),(3,0),(3,1),(2,1),(1,1),(0,1),(0,2)],[(4,1),(3,0),(3,1),(2,1),(1,1),(0,0),(0,1)],[(4,1),(3,0),(3,1),(2,1),(1,1),(1,2),(0,2)],[(4,1),(3,0),(3,1),(2,1),(1,1),(1,2),(0,1)],[(4,1),(3,0),(3,1),(2,1),(1,0),(1,1),(0,1)],[(4,1),(3,0),(3,1),(2,1),(1,0),(1,1),(0,0)],[(4,1),(3,0),(3,1),(2,1),(2,2),(1,2),(0,2)],[(4,1),(3,0),(3,1),(2,1),(2,2),(1,1),(0,1)],[(4,1),(3,0),(3,1),(2,0),(1,0),(0,0),(0,1)],[(4,1),(3,0),(3,1),(2,0),(1,0),(1,1),(0,1)],[(4,1),(3,0),(3,1),(2,0),(1,0),(1,1),(0,0)],[(4,1),(3,0),(3,1),(2,0),(2,1),(1,1),(0,1)],[(4,1),(3,0),(3,1),(2,0),(2,1),(1,0),(0,0)],[(4,1),(3,0),(3,1),(3,2),(2,2),(1,2),(0,2)],[(4,1),(3,0),(3,1),(3,2),(2,1),(1,1),(0,1)],[(4,1),(3,0),(3,1),(3,2),(2,0),(1,0),(0,0)],[(4,1),(4,2),(3,1),(2,1),(1,1),(0,0),(0,1)],[(4,1),(4,2),(3,1),(2,1),(1,0),(1,1),(0,1)],[(4,1),(4,2),(3,1),(2,1),(1,0),(1,1),(0,0)],[(4,1),(4,2),(3,1),(2,0),(2,1),(1,1),(0,1)],[(4,1),(4,2),(3,1),(2,0),(2,1),(1,0),(0,0)],[(4,1),(4,2),(3,0),(3,1),(2,1),(1,1),(0,1)],[(4,1),(4,2),(3,0),(3,1),(2,0),(1,0),(0,0)],[(4,0),(3,0),(2,0),(1,0),(0,0),(0,1),(0,2)],[(4,0),(3,0),(2,0),(1,0),(1,1),(0,1),(0,2)],[(4,0),(3,0),(2,0),(1,0),(1,1),(0,0),(0,1)],[(4,0),(3,0),(2,0),(1,0),(1,1),(1,2),(0,2)],[(4,0),(3,0),(2,0),(1,0),(1,1),(1,2),(0,1)],[(4,0),(3,0),(2,0),(1,0),(1,1),(1,2),(0,0)],[(4,0),(3,0),(2,0),(2,1),(1,1),(0,1),(0,2)],[(4,0),(3,0),(2,0),(2,1),(1,1),(0,0),(0,1)],[(4,0),(3,0),(2,0),(2,1),(1,1),(1,2),(0,2)],[(4,0),(3,0),(2,0),(2,1),(1,1),(1,2),(0,1)],[(4,0),(3,0),(2,0),(2,1),(1,0),(0,0),(0,1)],[(4,0),(3,0),(2,0),(2,1),(1,0),(1,1),(0,1)],[(4,0),(3,0),(2,0),(2,1),(1,0),(1,1),(0,0)],[(4,0),(3,0),(2,0),(2,1),(2,2),(1,2),(0,2)],[(4,0),(3,0),(2,0),(2,1),(2,2),(1,1),(0,1)],[(4,0),(3,0),(2,0),(2,1),(2,2),(1,0),(0,0)],[(4,0),(3,0),(3,1),(2,1),(1,1),(0,1),(0,2)],[(4,0),(3,0),(3,1),(2,1),(1,1),(0,0),(0,1)],[(4,0),(3,0),(3,1),(2,1),(1,1),(1,2),(0,2)],[(4,0),(3,0),(3,1),(2,1),(1,1),(1,2),(0,1)],[(4,0),(3,0),(3,1),(2,1),(1,0),(1,1),(0,1)],[(4,0),(3,0),(3,1),(2,1),(1,0),(1,1),(0,0)],[(4,0),(3,0),(3,1),(2,1),(2,2),(1,2),(0,2)],[(4,0),(3,0),(3,1),(2,1),(2,2),(1,1),(0,1)],[(4,0),(3,0),(3,1),(2,0),(1,0),(0,0),(0,1)],[(4,0),(3,0),(3,1),(2,0),(1,0),(1,1),(0,1)],[(4,0),(3,0),(3,1),(2,0),(1,0),(1,1),(0,0)],[(4,0),(3,0),(3,1),(2,0),(2,1),(1,1),(0,1)],[(4,0),(3,0),(3,1),(2,0),(2,1),(1,0),(0,0)],[(4,0),(3,0),(3,1),(3,2),(2,2),(1,2),(0,2)],[(4,0),(3,0),(3,1),(3,2),(2,1),(1,1),(0,1)],[(4,0),(3,0),(3,1),(3,2),(2,0),(1,0),(0,0)],[(4,0),(4,1),(3,1),(2,1),(1,1),(0,1),(0,2)],[(4,0),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)],[(4,0),(4,1),(3,1),(2,1),(1,1),(1,2),(0,2)],[(4,0),(4,1),(3,1),(2,1),(1,1),(1,2),(0,1)],[(4,0),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)],[(4,0),(4,1),(3,1),(2,1),(1,0),(1,1),(0,0)],[(4,0),(4,1),(3,1),(2,1),(2,2),(1,2),(0,2)],[(4,0),(4,1),(3,1),(2,1),(2,2),(1,1),(0,1)],[(4,0),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)],[(4,0),(4,1),(3,1),(2,0),(2,1),(1,0),(0,0)],[(4,0),(4,1),(3,1),(3,2),(2,2),(1,2),(0,2)],[(4,0),(4,1),(3,1),(3,2),(2,1),(1,1),(0,1)],[(4,0),(4,1),(3,0),(2,0),(1,0),(0,0),(0,1)],[(4,0),(4,1),(3,0),(2,0),(1,0),(1,1),(0,1)],[(4,0),(4,1),(3,0),(2,0),(1,0),(1,1),(0,0)],[(4,0),(4,1),(3,0),(2,0),(2,1),(1,1),(0,1)],[(4,0),(4,1),(3,0),(2,0),(2,1),(1,0),(0,0)],[(4,0),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)],[(4,0),(4,1),(3,0),(3,1),(2,0),(1,0),(0,0)],[(4,0),(4,1),(4,2),(3,2),(2,2),(1,2),(0,2)],[(4,0),(4,1),(4,2),(3,1),(2,1),(1,1),(0,1)],[(4,0),(4,1),(4,2),(3,0),(2,0),(1,0),(0,0)]] := by decide
theorem no_tiling7 (s : List ICell) (hs : s∈shapesAdj 7) (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement) (len : tiles.length=7) (partition : (tiles.flatMap cells).Perm (square 7)) (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) : False := by
  rw [shapes7_eq] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,2),(1,2),(0,0),(0,1),(0,2)]:List ICell).Perm (r7_0.map q.act) := by decide
    have h := tiling_implies_search 7 r7_0 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_0_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,2),(1,1),(1,2),(0,0),(0,1)]:List ICell).Perm (r7_1.map q.act) := by decide
    have h := tiling_implies_search 7 r7_1 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_1_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,2),(1,0),(1,1),(1,2),(0,2)]:List ICell).Perm (r7_2.map q.act) := by decide
    have h := tiling_implies_search 7 r7_2 ⟨(0, 2),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_2_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,2),(1,0),(1,1),(1,2),(0,1)]:List ICell).Perm (r7_3.map q.act) := by decide
    have h := tiling_implies_search 7 r7_3 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_3_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,2),(1,0),(1,1),(1,2),(0,0)]:List ICell).Perm (r7_4.map q.act) := by decide
    have h := tiling_implies_search 7 r7_4 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_4_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,1),(2,2),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_5.map q.act) := by decide
    have h := tiling_implies_search 7 r7_5 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_5_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,1),(2,2),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_6.map q.act) := by decide
    have h := tiling_implies_search 7 r7_6 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_6_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,1),(2,2),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_7.map q.act) := by decide
    have h := tiling_implies_search 7 r7_7 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_7_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,0),(2,1),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_8.map q.act) := by decide
    have h := tiling_implies_search 7 r7_8 ⟨(0, 2),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_8_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,0),(2,1),(2,2),(1,1),(0,1)]:List ICell).Perm (r7_9.map q.act) := by decide
    have h := tiling_implies_search 7 r7_9 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_9_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,2),(2,0),(2,1),(2,2),(1,0),(0,0)]:List ICell).Perm (r7_10.map q.act) := by decide
    have h := tiling_implies_search 7 r7_10 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_10_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,1),(3,2),(2,1),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_11.map q.act) := by decide
    have h := tiling_implies_search 7 r7_11 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_11_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,1),(3,2),(2,1),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_12.map q.act) := by decide
    have h := tiling_implies_search 7 r7_12 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_12_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,1),(3,2),(2,1),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_13.map q.act) := by decide
    have h := tiling_implies_search 7 r7_13 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_13_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,1),(3,2),(2,0),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_14.map q.act) := by decide
    have h := tiling_implies_search 7 r7_14 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_14_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,2),(3,1),(3,2),(2,0),(2,1),(1,0),(0,0)]:List ICell).Perm (r7_7.map q.act) := by decide
    have h := tiling_implies_search 7 r7_7 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_7_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,2),(3,0),(3,1),(3,2),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_2.map q.act) := by decide
    have h := tiling_implies_search 7 r7_2 ⟨(0, 2),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_2_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,2),(3,0),(3,1),(3,2),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_15.map q.act) := by decide
    have h := tiling_implies_search 7 r7_15 ⟨(0, 1),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_15_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,2),(3,0),(3,1),(3,2),(2,0),(1,0),(0,0)]:List ICell).Perm (r7_4.map q.act) := by decide
    have h := tiling_implies_search 7 r7_4 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_4_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,1),(1,1),(0,0),(0,1),(0,2)]:List ICell).Perm (r7_16.map q.act) := by decide
    have h := tiling_implies_search 7 r7_16 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_16_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,1),(1,1),(1,2),(0,0),(0,1)]:List ICell).Perm (r7_17.map q.act) := by decide
    have h := tiling_implies_search 7 r7_17 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_17_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,1),(3,1),(2,1),(1,0),(1,1),(0,1),(0,2)]:List ICell).Perm (r7_17.map q.act) := by decide
    have h := tiling_implies_search 7 r7_17 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_17_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,1),(1,0),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_18.map q.act) := by decide
    have h := tiling_implies_search 7 r7_18 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_18_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,1),(3,1),(2,1),(1,0),(1,1),(1,2),(0,2)]:List ICell).Perm (r7_15.map q.act) := by decide
    have h := tiling_implies_search 7 r7_15 ⟨(0, 1),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_15_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,1),(1,0),(1,1),(1,2),(0,1)]:List ICell).Perm (r7_19.map q.act) := by decide
    have h := tiling_implies_search 7 r7_19 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_19_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(3,1),(2,1),(1,0),(1,1),(1,2),(0,0)]:List ICell).Perm (r7_15.map q.act) := by decide
    have h := tiling_implies_search 7 r7_15 ⟨(0, 1),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_15_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,1),(2,2),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_20.map q.act) := by decide
    have h := tiling_implies_search 7 r7_20 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_20_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,1),(2,2),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_21.map q.act) := by decide
    have h := tiling_implies_search 7 r7_21 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_21_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(3,1),(2,1),(2,2),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_14.map q.act) := by decide
    have h := tiling_implies_search 7 r7_14 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_14_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,1),(3,1),(2,0),(2,1),(1,1),(0,1),(0,2)]:List ICell).Perm (r7_20.map q.act) := by decide
    have h := tiling_implies_search 7 r7_20 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_20_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,0),(2,1),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_22.map q.act) := by decide
    have h := tiling_implies_search 7 r7_22 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_22_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,1),(3,1),(2,0),(2,1),(1,1),(1,2),(0,2)]:List ICell).Perm (r7_14.map q.act) := by decide
    have h := tiling_implies_search 7 r7_14 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_14_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,1),(3,1),(2,0),(2,1),(1,1),(1,2),(0,1)]:List ICell).Perm (r7_21.map q.act) := by decide
    have h := tiling_implies_search 7 r7_21 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_21_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,0),(2,1),(1,0),(0,0),(0,1)]:List ICell).Perm (r7_23.map q.act) := by decide
    have h := tiling_implies_search 7 r7_23 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_23_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,0),(2,1),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_24.map q.act) := by decide
    have h := tiling_implies_search 7 r7_24 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_24_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,0),(2,1),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_25.map q.act) := by decide
    have h := tiling_implies_search 7 r7_25 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_25_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,1),(3,1),(2,0),(2,1),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_9.map q.act) := by decide
    have h := tiling_implies_search 7 r7_9 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_9_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(2,0),(2,1),(2,2),(1,1),(0,1)]:List ICell).Perm (r7_26.map q.act) := by decide
    have h := tiling_implies_search 7 r7_26 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_26_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(3,1),(2,0),(2,1),(2,2),(1,0),(0,0)]:List ICell).Perm (r7_9.map q.act) := by decide
    have h := tiling_implies_search 7 r7_9 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_9_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(3,2),(2,1),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_27.map q.act) := by decide
    have h := tiling_implies_search 7 r7_27 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_27_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,1),(3,2),(2,1),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_28.map q.act) := by decide
    have h := tiling_implies_search 7 r7_28 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_28_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(3,1),(3,2),(2,1),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_12.map q.act) := by decide
    have h := tiling_implies_search 7 r7_12 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_12_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(3,1),(3,2),(2,0),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_21.map q.act) := by decide
    have h := tiling_implies_search 7 r7_21 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_21_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(3,1),(3,2),(2,0),(2,1),(1,0),(0,0)]:List ICell).Perm (r7_6.map q.act) := by decide
    have h := tiling_implies_search 7 r7_6 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_6_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,1),(1,1),(0,1),(0,2)]:List ICell).Perm (r7_27.map q.act) := by decide
    have h := tiling_implies_search 7 r7_27 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_27_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,1),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_29.map q.act) := by decide
    have h := tiling_implies_search 7 r7_29 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_29_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,1),(1,1),(1,2),(0,2)]:List ICell).Perm (r7_12.map q.act) := by decide
    have h := tiling_implies_search 7 r7_12 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_12_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,1),(1,1),(1,2),(0,1)]:List ICell).Perm (r7_28.map q.act) := by decide
    have h := tiling_implies_search 7 r7_28 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_28_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,1),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_30.map q.act) := by decide
    have h := tiling_implies_search 7 r7_30 ⟨(0, 1),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_30_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,1),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_31.map q.act) := by decide
    have h := tiling_implies_search 7 r7_31 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_31_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,1),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_6.map q.act) := by decide
    have h := tiling_implies_search 7 r7_6 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_6_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,1),(2,2),(1,1),(0,1)]:List ICell).Perm (r7_21.map q.act) := by decide
    have h := tiling_implies_search 7 r7_21 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_21_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,0),(1,0),(0,0),(0,1)]:List ICell).Perm (r7_32.map q.act) := by decide
    have h := tiling_implies_search 7 r7_32 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_32_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,0),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_33.map q.act) := by decide
    have h := tiling_implies_search 7 r7_33 ⟨(0, 1),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_33_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,1⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,0),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_31.map q.act) := by decide
    have h := tiling_implies_search 7 r7_31 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_31_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,0),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_24.map q.act) := by decide
    have h := tiling_implies_search 7 r7_24 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_24_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,1⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(2,0),(2,1),(1,0),(0,0)]:List ICell).Perm (r7_25.map q.act) := by decide
    have h := tiling_implies_search 7 r7_25 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_25_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(3,2),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_3.map q.act) := by decide
    have h := tiling_implies_search 7 r7_3 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_3_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(3,2),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_19.map q.act) := by decide
    have h := tiling_implies_search 7 r7_19 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_19_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(3,0),(3,1),(3,2),(2,0),(1,0),(0,0)]:List ICell).Perm (r7_3.map q.act) := by decide
    have h := tiling_implies_search 7 r7_3 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_3_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,1),(4,2),(3,1),(2,1),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_34.map q.act) := by decide
    have h := tiling_implies_search 7 r7_34 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_34_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(4,2),(3,1),(2,1),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_27.map q.act) := by decide
    have h := tiling_implies_search 7 r7_27 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_27_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(4,2),(3,1),(2,1),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_11.map q.act) := by decide
    have h := tiling_implies_search 7 r7_11 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_11_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(4,2),(3,1),(2,0),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_20.map q.act) := by decide
    have h := tiling_implies_search 7 r7_20 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_20_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(4,2),(3,1),(2,0),(2,1),(1,0),(0,0)]:List ICell).Perm (r7_5.map q.act) := by decide
    have h := tiling_implies_search 7 r7_5 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_5_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(4,2),(3,0),(3,1),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_17.map q.act) := by decide
    have h := tiling_implies_search 7 r7_17 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_17_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,1),(4,2),(3,0),(3,1),(2,0),(1,0),(0,0)]:List ICell).Perm (r7_1.map q.act) := by decide
    have h := tiling_implies_search 7 r7_1 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_1_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(1,0),(0,0),(0,1),(0,2)]:List ICell).Perm (r7_0.map q.act) := by decide
    have h := tiling_implies_search 7 r7_0 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_0_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(1,0),(1,1),(0,1),(0,2)]:List ICell).Perm (r7_1.map q.act) := by decide
    have h := tiling_implies_search 7 r7_1 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_1_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(1,0),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_18.map q.act) := by decide
    have h := tiling_implies_search 7 r7_18 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_18_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(1,0),(1,1),(1,2),(0,2)]:List ICell).Perm (r7_4.map q.act) := by decide
    have h := tiling_implies_search 7 r7_4 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_4_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(1,0),(1,1),(1,2),(0,1)]:List ICell).Perm (r7_3.map q.act) := by decide
    have h := tiling_implies_search 7 r7_3 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_3_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(1,0),(1,1),(1,2),(0,0)]:List ICell).Perm (r7_2.map q.act) := by decide
    have h := tiling_implies_search 7 r7_2 ⟨(0, 2),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_2_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(2,1),(1,1),(0,1),(0,2)]:List ICell).Perm (r7_5.map q.act) := by decide
    have h := tiling_implies_search 7 r7_5 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_5_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(2,1),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_23.map q.act) := by decide
    have h := tiling_implies_search 7 r7_23 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_23_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(2,1),(1,1),(1,2),(0,2)]:List ICell).Perm (r7_7.map q.act) := by decide
    have h := tiling_implies_search 7 r7_7 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_7_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(2,1),(1,1),(1,2),(0,1)]:List ICell).Perm (r7_6.map q.act) := by decide
    have h := tiling_implies_search 7 r7_6 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_6_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(2,1),(1,0),(0,0),(0,1)]:List ICell).Perm (r7_22.map q.act) := by decide
    have h := tiling_implies_search 7 r7_22 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_22_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(2,1),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_25.map q.act) := by decide
    have h := tiling_implies_search 7 r7_25 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_25_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(2,1),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_24.map q.act) := by decide
    have h := tiling_implies_search 7 r7_24 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_24_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(2,1),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_10.map q.act) := by decide
    have h := tiling_implies_search 7 r7_10 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_10_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(2,1),(2,2),(1,1),(0,1)]:List ICell).Perm (r7_9.map q.act) := by decide
    have h := tiling_implies_search 7 r7_9 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_9_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(2,0),(2,1),(2,2),(1,0),(0,0)]:List ICell).Perm (r7_8.map q.act) := by decide
    have h := tiling_implies_search 7 r7_8 ⟨(0, 2),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_8_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,1),(1,1),(0,1),(0,2)]:List ICell).Perm (r7_11.map q.act) := by decide
    have h := tiling_implies_search 7 r7_11 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_11_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,1),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_32.map q.act) := by decide
    have h := tiling_implies_search 7 r7_32 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_32_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,1),(1,1),(1,2),(0,2)]:List ICell).Perm (r7_13.map q.act) := by decide
    have h := tiling_implies_search 7 r7_13 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_13_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,1),(1,1),(1,2),(0,1)]:List ICell).Perm (r7_12.map q.act) := by decide
    have h := tiling_implies_search 7 r7_12 ⟨(0, 1),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_12_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,1),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_31.map q.act) := by decide
    have h := tiling_implies_search 7 r7_31 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_31_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,1),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_33.map q.act) := by decide
    have h := tiling_implies_search 7 r7_33 ⟨(0, 1),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_33_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,1),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_7.map q.act) := by decide
    have h := tiling_implies_search 7 r7_7 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_7_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,1),(2,2),(1,1),(0,1)]:List ICell).Perm (r7_14.map q.act) := by decide
    have h := tiling_implies_search 7 r7_14 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_14_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,0),(1,0),(0,0),(0,1)]:List ICell).Perm (r7_29.map q.act) := by decide
    have h := tiling_implies_search 7 r7_29 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_29_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,0),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_31.map q.act) := by decide
    have h := tiling_implies_search 7 r7_31 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_31_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,0),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_30.map q.act) := by decide
    have h := tiling_implies_search 7 r7_30 ⟨(0, 1),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_30_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,0),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_25.map q.act) := by decide
    have h := tiling_implies_search 7 r7_25 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_25_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,1⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(2,0),(2,1),(1,0),(0,0)]:List ICell).Perm (r7_24.map q.act) := by decide
    have h := tiling_implies_search 7 r7_24 ⟨(0, 1),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_24_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(3,2),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_4.map q.act) := by decide
    have h := tiling_implies_search 7 r7_4 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_4_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(3,2),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_15.map q.act) := by decide
    have h := tiling_implies_search 7 r7_15 ⟨(0, 1),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_15_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,0),(3,0),(3,1),(3,2),(2,0),(1,0),(0,0)]:List ICell).Perm (r7_2.map q.act) := by decide
    have h := tiling_implies_search 7 r7_2 ⟨(0, 2),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_2_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,2⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(2,1),(1,1),(0,1),(0,2)]:List ICell).Perm (r7_34.map q.act) := by decide
    have h := tiling_implies_search 7 r7_34 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_34_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,false,0,0⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(2,1),(1,1),(0,0),(0,1)]:List ICell).Perm (r7_35.map q.act) := by decide
    have h := tiling_implies_search 7 r7_35 ⟨(0, 0),by decide,rfl⟩ ⟨(4, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_35_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(2,1),(1,1),(1,2),(0,2)]:List ICell).Perm (r7_11.map q.act) := by decide
    have h := tiling_implies_search 7 r7_11 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_11_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(2,1),(1,1),(1,2),(0,1)]:List ICell).Perm (r7_27.map q.act) := by decide
    have h := tiling_implies_search 7 r7_27 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_27_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(2,1),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_29.map q.act) := by decide
    have h := tiling_implies_search 7 r7_29 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_29_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,1⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(2,1),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_32.map q.act) := by decide
    have h := tiling_implies_search 7 r7_32 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_32_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(2,1),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_5.map q.act) := by decide
    have h := tiling_implies_search 7 r7_5 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_5_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(2,1),(2,2),(1,1),(0,1)]:List ICell).Perm (r7_20.map q.act) := by decide
    have h := tiling_implies_search 7 r7_20 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_20_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(2,0),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_22.map q.act) := by decide
    have h := tiling_implies_search 7 r7_22 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_22_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,1⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(2,0),(2,1),(1,0),(0,0)]:List ICell).Perm (r7_23.map q.act) := by decide
    have h := tiling_implies_search 7 r7_23 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_23_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(3,2),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_1.map q.act) := by decide
    have h := tiling_implies_search 7 r7_1 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_1_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,1),(3,2),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_17.map q.act) := by decide
    have h := tiling_implies_search 7 r7_17 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_17_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨false,true,0,1⟩⟩
    have eq : ([(4,0),(4,1),(3,0),(2,0),(1,0),(0,0),(0,1)]:List ICell).Perm (r7_35.map q.act) := by decide
    have h := tiling_implies_search 7 r7_35 ⟨(0, 0),by decide,rfl⟩ ⟨(4, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_35_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,0),(2,0),(1,0),(1,1),(0,1)]:List ICell).Perm (r7_32.map q.act) := by decide
    have h := tiling_implies_search 7 r7_32 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_32_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,1⟩⟩
    have eq : ([(4,0),(4,1),(3,0),(2,0),(1,0),(1,1),(0,0)]:List ICell).Perm (r7_29.map q.act) := by decide
    have h := tiling_implies_search 7 r7_29 ⟨(0, 0),by decide,rfl⟩ ⟨(3, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_29_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,0),(2,0),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_23.map q.act) := by decide
    have h := tiling_implies_search 7 r7_23 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_23_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,1⟩⟩
    have eq : ([(4,0),(4,1),(3,0),(2,0),(2,1),(1,0),(0,0)]:List ICell).Perm (r7_22.map q.act) := by decide
    have h := tiling_implies_search 7 r7_22 ⟨(0, 0),by decide,rfl⟩ ⟨(2, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_22_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(3,0),(3,1),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_18.map q.act) := by decide
    have h := tiling_implies_search 7 r7_18 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_18_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,1⟩⟩
    have eq : ([(4,0),(4,1),(3,0),(3,1),(2,0),(1,0),(0,0)]:List ICell).Perm (r7_18.map q.act) := by decide
    have h := tiling_implies_search 7 r7_18 ⟨(0, 0),by decide,rfl⟩ ⟨(1, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_18_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(4,2),(3,2),(2,2),(1,2),(0,2)]:List ICell).Perm (r7_0.map q.act) := by decide
    have h := tiling_implies_search 7 r7_0 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_0_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,false,4,0⟩⟩
    have eq : ([(4,0),(4,1),(4,2),(3,1),(2,1),(1,1),(0,1)]:List ICell).Perm (r7_16.map q.act) := by decide
    have h := tiling_implies_search 7 r7_16 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_16_false] at h
    contradiction
  · subst s
    let q : FullPlacement := ⟨false,⟨true,true,4,2⟩⟩
    have eq : ([(4,0),(4,1),(4,2),(3,0),(2,0),(1,0),(0,0)]:List ICell).Perm (r7_0.map q.act) := by decide
    have h := tiling_implies_search 7 r7_0 ⟨(0, 0),by decide,rfl⟩ ⟨(0, 0),by decide,rfl⟩ board7_nodup tiles cells (fun t => (place t).comp q) len partition (transport_copies _ _ q eq tiles cells place copies)
    rw [r7_0_false] at h
    contradiction
#print axioms no_tiling7
end FiniteOrbit
