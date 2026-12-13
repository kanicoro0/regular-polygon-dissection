import PolygonDissection.Research.RowGraph.Axis
import PolygonDissection.Research.RowGraph.AngularEuler
import PolygonDissection.Research.EndpointGeometry.BoundaryMarks

/-! # The exterior of an arbitrary convex polygonal tiling

Convexity turns the directed left germ of every exterior raw
cell into a supporting half-plane. This supplies the strict
exterior-angle condition at every intrinsic corner.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

/-- The original geometric inputs on one shore. -/
structure Tiling {K : Type*} (H : Set Plane) (P : K → Set Plane) : Prop where
  host : SimplePolygon H
  convex : Convex ℝ H
  pieces : ∀ i, SimplePolygon (P i)
  cover : (⋃ i, P i) = H
  disjoint : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))

/-- A left-facing exterior germ on a convex body determines
a global right support. -/
theorem right_support {H : Set Plane} (host : SimplePolygon H) (conv : Convex ℝ H)
    {a b : Plane} (ha : a ∈ H) (hb : b ∈ H)
    (side : SideAt ((interior H)ᶜ) a b (edgePoint a b (1/2)) true)
    (z : Plane) (hz : z ∈ H) : signedLine a b z ≤ 0 := by
  obtain ⟨U,op,mid,s⟩ := side
  let m := edgePoint a b (1/2)
  have hm : m ∈ H := conv.segment_subset ha hb (by
    rw [← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩)
  obtain ⟨t,lo,hi,u⟩ := LeafStraightRuns.short_ray m z U op mid
  have inH : edgePoint m z t ∈ H := conv.segment_subset hm hz (by
    rw [← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨t,⟨lo.le,hi.le⟩,rfl⟩)
  have edge : signedLine a b (edgePoint m z t) = t * signedLine a b z := by
    unfold signedLine
    dsimp only [m,edgePoint,AffineSectorTransport.det]
    ring
  by_contra! bad
  have inside := (s (edgePoint m z t) u).mpr (by rw [edge]; exact mul_pos lo bad)
  rw [(exterior_data H host.1.isClosed (Secant.simple_regular _ host)).1]
    at inside
  exact inside inH

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
local notation "D" => w.data
local notation "O" => Occurrence w.n w.s
local notation "X" => Corner w.data

include B

theorem raw : Nonempty (Raw (withExterior H P)) :=
  ⟨(Secant.dissection H P B.host B.pieces B.cover B.disjoint).choose⟩

omit [Fintype K] in
theorem closed : ∀ i, IsClosed (withExterior H P i)
  | none => isOpen_interior.isClosed_compl
  | some j => (B.pieces j).1.isClosed

omit [Fintype K] in
theorem regular : ∀ i, closure (interior (withExterior H P i)) = withExterior H P i
  | none => (exterior_data H B.host.1.isClosed (Secant.simple_regular _ B.host)).2.1
  | some j => Secant.simple_regular _ (B.pieces j)

omit [Fintype K] in
theorem apart : Pairwise fun i j =>
    Disjoint (interior (withExterior H P i)) (interior (withExterior H P j)) :=
  (Secant.exterior_cover H P B.host.1.isClosed (Secant.simple_regular _ B.host)
    (fun j => (B.pieces j).1.isClosed) (fun j => Secant.simple_regular _ (B.pieces j))
    B.cover B.disjoint).2.2.2

/-- Two distinct closed pieces at a nonvertex exhaust the owners,
including the exterior. -/
theorem two_owners (x : Plane) (miss : x ∉ w.vertices) :
    ∀ i j k, i ≠ j → x ∈ withExterior H P i → x ∈ withExterior H P j →
      x ∈ withExterior H P k → k = i ∨ k = j :=
  Secant.at_most_two w.size w.distinct w.boundary w.intersections w.vertex_mem
    B.closed B.regular B.apart x miss

theorem rays : RayUnique w := fun p =>
  Secant.ray_injective D w.vertices w.size w.distinct w.boundary
    w.intersections w.exactParams w.vertex_mem B.apart p

theorem positive (p) (d : Fiber D p) : 0 < sectorAngle D p d :=
  sector_pos D p (B.rays w p) d

theorem exterior_mem (d : O) (ext : d.1 = none) : w.data.start d ∈ H ∧ w.data.finish d ∈ H := by
  have sub := (raw_boundary_rays w.data w.vertices w.boundary w.exactParams d).1
  rw [SimplePolygonLocal.edgeSet_eq_segment,ext,Secant.outside_frontier B.host] at sub
  exact ⟨B.host.1.isClosed.frontier_subset (sub (left_mem_segment ℝ _ _)),
    B.host.1.isClosed.frontier_subset (sub (right_mem_segment ℝ _ _))⟩

theorem support (d : O) (ext : d.1 = none) (z : Plane) (hz : z ∈ H) :
    signedLine (w.data.start d) (w.data.finish d) z ≤ 0 := by
  obtain ⟨ha,hb⟩ := B.exterior_mem w d ext
  have left : SideAt (withExterior H P d.1) (w.data.start d) (w.data.finish d)
      (edgePoint (w.data.start d) (w.data.finish d) (1/2)) true := w.data.left_germ d.1 d.2
  rw [ext] at left
  exact right_support B.host B.convex ha hb left z hz

theorem exterior_angle (d : O) (ext : d.1 = none) : Real.pi ≤ rawAngle D d := by
  have pos : 0 < rawAngle D d := B.positive w _
    (⟨d,rfl⟩ : Fiber D (w.data.start d))
  have sup := B.support w d ext _ (B.exterior_mem w (w.data.phi.symm d) ext).1
  by_contra! small
  have sin := Real.sin_pos_of_pos_of_lt_pi pos small
  rw [rawAngle_turn] at sin
  have nz : w.data.start d ≠ w.data.finish d := w.data.nondegenerate d.1 d.2
  have nz' : w.data.start (w.data.phi.symm d) ≠ w.data.start d := by
    rw [← prev_finish D d]
    exact w.data.nondegenerate _ _
  have det := mul_pos (mul_pos (norm_pos_iff.mpr (displacement_ne _ _ nz))
    (norm_pos_iff.mpr (displacement_ne _ _ nz'.symm))) sin
  rw [DirectedAngle.turn_det] at det
  exact not_lt.mpr sup det

theorem exterior_reflex (d : O) (ext : d.1 = none) (trueAt : IsCorner w d) :
    Real.pi < rawAngle D d :=
  lt_of_le_of_ne (B.exterior_angle w d ext) ((LeafAngleSupply.true_iff D w.vertices w.size
    w.distinct w.boundary w.intersections w.exactParams w.vertex_mem d).mp trueAt).symm

/-- Intrinsic corners of the host, enumerated by this subdivision. -/
def corners (w : Raw (withExterior H P)) : Finset Plane :=
  w.vertices.filter (trueCorner H)

omit [Fintype K] in
theorem ext_corner {p : Plane} :
    trueCorner (withExterior H P none) p ↔ trueCorner H p := by
  unfold trueCorner locallyStraight
  rw [Secant.outside_frontier B.host]

theorem cover_corner {p : Plane} (hp : trueCorner H p) :
    ∃! d : O, d.1 = none ∧ w.data.start d = p :=
  corner_occurrence D w.vertices w.size w.distinct w.boundary w.intersections w.exactParams
    w.vertex_mem none p (B.ext_corner.mpr hp)

theorem mem_corners {p : Plane} : p ∈ corners w ↔ trueCorner H p := by
  rw [corners, Finset.mem_filter]
  refine ⟨And.right, fun hp => ⟨?_,hp⟩⟩
  obtain ⟨d,⟨_,rfl⟩,_⟩ := B.cover_corner w hp
  exact w.start_mem_vertices d

theorem profile : CornerProfile w (corners w) where
  stop d hd := by rw [EndpointGeometry.IsCorner,hd,B.ext_corner,B.mem_corners]
  cover p hp := by
    obtain ⟨d,⟨h1,h2⟩,_⟩ := B.cover_corner w ((B.mem_corners w).mp hp)
    exact ⟨d,h2,h1⟩

theorem corner_in (x : X) (hx : w.edges.owner x = none) :
    w.edges.p x ∈ corners w :=
  ((B.profile w).stop _ hx).mp x.property

theorem corner_out (x : X) (hx : w.edges.owner x = none) :
    w.edges.q x ∈ corners w := B.corner_in w (truePerm D x) ((LeafTrueRuns.nextTrue_owner D x).trans hx)

end Tiling

end
end PolygonDissection.Research.RowGraph
