import MaskBridge
import Reflect
namespace RowParity
open FiniteCover

structure MaskRep where
  shape : List ICell
  tree : RejectTree Nat

def verifyRep (n : Nat) (r : MaskRep) : Bool :=
  r.shape.any (fun c=>decide (c.1=0)) &&
  r.shape.any (fun c=>decide (c.2=0)) &&
  r.shape.all (fun c=>decide (0≤c.1 ∧ 0≤c.2)) &&
  checkMask (candidateMasks n r.shape) n (maskOf (boardIds n)) r.tree

theorem verifyRep_reject (n : Nat) (r : MaskRep) (h : verifyRep n r=true)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (r.shape.map (place t).act)) : False := by
  unfold verifyRep at h
  have h1:=Bool.and_eq_true_iff.mp h
  have h2:=Bool.and_eq_true_iff.mp h1.1
  have h3:=Bool.and_eq_true_iff.mp h2.1
  obtain ⟨a,ha,hax⟩:=List.any_eq_true.mp h3.1
  obtain ⟨b,hb,hby⟩:=List.any_eq_true.mp h3.2
  exact maskTree_reject_tiling n r.shape r.tree ⟨a,ha,of_decide_eq_true hax⟩
    ⟨b,hb,of_decide_eq_true hby⟩ (fun c hc=>of_decide_eq_true (List.all_eq_true.mp h2.2 c hc))
    h1.2 tiles cells place partition copies

structure OrbitWitness where
  rid : Nat
  transform : FullPlacement

def witnessCheck (rs : List MaskRep) (s : List ICell) (w : OrbitWitness) : Bool :=
  match rs[w.rid]? with
  | none => false
  | some r => decide (s.Perm (r.shape.map w.transform.act))

def orbitCheck (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness) : Bool :=
  decide (ss.length=ws.length) && (ss.zip ws).all (fun (s,w)=>witnessCheck rs s w)

theorem orbit_reject (n : Nat) (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness)
    (checked : rs.all (verifyRep n)=true) (covered : orbitCheck ss rs ws=true)
    (s : List ICell) (hs : s∈ss)
    (tiles : List τ) (cells : τ→List Cell) (place : τ→FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (s.map (place t).act)) : False := by
  have co := Bool.and_eq_true_iff.mp covered
  obtain ⟨w,hw⟩ := zip_cover_left ss ws (of_decide_eq_true co.1) s hs
  have chk := List.all_eq_true.mp co.2 (s,w) hw
  change witnessCheck rs s w=true at chk
  unfold witnessCheck at chk
  split at chk
  · contradiction
  · rename_i r hr
    have hrm : r∈rs := List.mem_of_getElem? hr
    exact verifyRep_reject n r (List.all_eq_true.mp checked r hrm) tiles cells
      (fun t=>(place t).comp w.transform) partition
      (transport_copies s r.shape w.transform (of_decide_eq_true chk) tiles cells place copies)

theorem no_width_two_orbit (n : Nat) (hn : 3≤n)
    (ss : List (List ICell)) (rs : List MaskRep) (ws : List OrbitWitness)
    (enumerated : shapesDP n=ss) (checked : rs.all (verifyRep n)=true) (covered : orbitCheck ss rs ws=true)
    (proto : List ICell) (size : proto.length=n) (distinct : proto.Nodup)
    (conn : IConnected proto)
    (u v : ICell) (hu : u∈proto) (hv : v∈proto)
    (left : u.1=0) (right : v.1=(n-3:Nat))
    (bound : ∀ c∈proto, 0≤c.1 ∧ c.1<(n-2:Nat))
    (tiles : List τ) (cells : τ → List Cell) (place : τ → FullPlacement)
    (partition : (tiles.flatMap cells).Perm (square n))
    (copies : ∀ t∈tiles, ((cells t).map asInt).Perm (proto.map (place t).act)) : False := by
  obtain ⟨k, nd, sz, co, bd, cols, zy⟩ := normalize_width_two n hn proto size distinct conn u v hu hv left right bound
  let z := proto.map (translateDown k)
  obtain ⟨s,hs,p⟩ := shapesAdj_complete n z nd sz co bd cols zy
  have hs' : s∈ss := by
    rw [←enumerated,shapesDP_eq n (by omega)]
    exact hs
  have actual : ∀ t∈tiles, ((cells t).map asInt).Perm
      (s.map ((place t).shiftSourceY k).act) := by
    intro t ht
    have q := p.map ((place t).shiftSourceY k).act
    change ((proto.map (translateDown k)).map ((place t).shiftSourceY k).act).Perm _ at q
    rw [shift_copies] at q
    exact (copies t ht).trans q
  exact orbit_reject n ss rs ws checked covered s hs' tiles cells
     (fun t=>(place t).shiftSourceY k) partition actual

#print axioms no_width_two_orbit
end RowParity
