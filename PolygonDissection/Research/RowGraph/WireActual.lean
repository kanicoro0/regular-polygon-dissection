import PolygonDissection.Research.RowGraph.SlotMap

/-! # Both graphs and the cut circuits on the same two subdivisions

Pair the physical intervals directly. Both ends lift along the same
path, so the numbering into pairs is optional.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealAngleFiber LeafVDAngleBalance LeafRealPieces LeafVertexProjection
open LeafTreeSupport CornerDeletion
open scoped BigOperators

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

include B

theorem at_most_two (z : Plane) (hz : z ∉ w.vertices) (i j k : K) (ne : i ≠ j)
    (hi : z ∈ P i) (hj : z ∈ P j) (hk : z ∈ P k) : k = i ∨ k = j := by
  exact (B.two_owners w z hz
    (some i) (some j) (some k) (fun eq => ne (Option.some.inj eq)) hi hj hk).imp
    Option.some.inj Option.some.inj

end Tiling

namespace Diagram
universe v
variable {K : Type v} [Fintype K] {H G : Set Plane} {P Q : K → Set Plane} {f : K → RigidMotion}
variable (D : Diagram H G P Q f)

open LeafPairTransport LeafActualVD

theorem occurrences :
    ∃ E' : Type v, Finite E' ∧ ∃ (g : Occ E' ≃ D.Intervals) (L : E' → ℝ) (r : E' → Bool),
      (∀ e, 0 < L e) ∧ (∀ i, D.physicalLength (g i) = L i.1) ∧
      ∀ i b, D.encode (g (mate i),xor b (r i.1)) = D.matePort (D.encode (g i,b)) := by
  obtain ⟨E',fin,g,L,r,pos,len,reach⟩ := actual_occurrences D.T D.S D.t.vertices D.s.vertices
    (fun i => (D.left.pieces i).1.isClosed) (fun i => (D.right.pieces i).1.isClosed)
    (D.left.at_most_two D.t) (D.right.at_most_two D.s) f D.move
  let u := g.trans D.base.symm
  have baseEq (i) : D.base (u i) = g i := D.base.apply_symm_apply _
  refine ⟨E',fin,u,L,r,pos,?_,?_⟩
  · intro i
    rw [physicalLength,baseEq]
    exact len _
  intro i b
  symm
  apply partner_eq _ _ D.unique
  · intro eq
    exact mate_ne i (u.injective (congrArg Prod.fst (D.encode.injective eq)))
  rw [encode_val,encode_val]
  change Reach D.congruent D.coincident ((D.base (u i)).val,b)
    ((D.base (u (mate i))).val,xor b (r i.1))
  rw [baseEq,baseEq]
  exact reach _ _

variable {L : ℝ}

theorem wired_exists (p : 0 < L) :
    ∃ W : Wiring D.Intervals, W.toTrack = D.tracks L ∧
      ∀ d, D.encode (W.move d) = D.matePort (D.encode d) := by
  obtain ⟨m,r,inv,ne,twist,size,path⟩ := pair_free_edges D.T D.S D.base
    (EndpointGeometry.opposite_unique _ _ D.ht D.hs) f D.move
  have iso (x) : (D.tracks L).len (m x) = (D.tracks L).len x := by
    rw [D.read_length p,D.read_length p,physicalLength,physicalLength,size]
  refine ⟨⟨D.tracks L,m,r,inv,ne,twist,iso⟩,rfl,?_⟩
  rintro ⟨x,b⟩
  change D.encode (m x,xor b (r x)) = _
  symm
  apply partner_eq _ _ D.unique
  · exact fun h => ne x (congrArg Prod.fst (D.encode.injective h))
  rw [D.encode_val,D.encode_val]
  exact path x b

def wiring (p : 0 < L) := (D.wired_exists p).choose

theorem wire_track (p : 0 < L) : (D.wiring p).toTrack = D.tracks L :=
  (D.wired_exists p).choose_spec.1

theorem wire_move (p : 0 < L) (d) :
    D.encode ((D.wiring p).move d) = D.matePort (D.encode d) :=
  (D.wired_exists p).choose_spec.2 d

theorem wire_join (p : 0 < L) (d) :
    D.encode ((D.wiring p).join d) = D.localLink (D.encode d) := by
  rw [D.wire_track]
  exact D.link_encode p _

theorem wiring_ordered {M : ℝ} (p : Equilateral H L) (q : Equilateral G M) :
    (D.wiring p.pos).Ordered (M/L) := by
  rw [D.wire_track]
  exact D.tracks_ordered p q
end Diagram

end
end PolygonDissection.Research.RowGraph
