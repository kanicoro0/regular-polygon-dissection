import PolygonDissection.Research.RowGraph.Cotangent
import PolygonDissection.Research.RowGraph.FaceWalk

/-! # Evaluating the projected sum on the host boundary -/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation
open LeafRealPieces LeafTrueRuns LeafDirectionalBoundary LeafProjectedArea LeafActualCongruence
open Aligned
open scoped ComplexConjugate Real

/-- Exterior angle information at a single corner fixes the outgoing direction. -/
theorem clockwise_turn {K : Type*} [Fintype K] {Q : Option K → Set Plane}
    (w : Raw Q) (x : Corner w.data) {m : ℕ}
    (ht : rawAngle w.data (truePerm w.data x).val = π + 2/(m:ℝ)*π) :
    dir (vector (w.edges.q x) (w.edges.q (truePerm w.data x))) =
      conj (Aligned.step m) * dir (vector (w.edges.p x) (w.edges.q x)) := by
  rw [chord_angle] at ht
  have flip : vector (w.edges.q x) (w.edges.p x) =
      - vector (w.edges.p x) (w.edges.q x) := by
    rw [vector_diff,vector_diff,neg_sub]
  rw [flip] at ht
  rw [Secant.dir_swing (vector_ne (w.edges.edge x).1),Secant.swing,ht,
    sub_add_cancel_left,rot_neg,Aligned.step]

namespace Tiling
variable {K : Type*} [Fintype K] {H : Set Plane} {P : K → Set Plane}
variable (B : Tiling H P) (w : Raw (withExterior H P))
variable {m : ℕ} {L : ℝ}
local notation "X" => FaceStops w none

include B

theorem face_count (a : Equiangular H m) : Fintype.card X = m := by
  rw [face_card]
  have e : {p // trueCorner (withExterior H P none) p} ≃ {p // trueCorner H p} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => B.ext_corner)
  rw [Nat.card_congr e, a.count]

theorem clockwise (a : Equiangular H m) (x : X) :
    dir (vector (w.edges.q x.val) (w.edges.q (truePerm w.data x.val))) =
      conj (Aligned.step m) * dir (vector (w.edges.p x.val) (w.edges.q x.val)) := by
  have ht := B.reflex_turn w a (truePerm w.data x.val)
    ((nextTrue_owner _ _).trans x.property)
  exact clockwise_turn w x.val ht

theorem shifted_area {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ) (o : Plane)
    (a : Regular H m L) (ok : 2 / (m : ℝ) ∈ allowed A) :
    edgeFace w (shifted l o) none = -((m : ℝ) * (Aligned.slope (Aligned.step m) / 2 * (l L)^2)) := by
  have len (x : FaceStops w none) :
      ‖(coord (w.edges.p ((faceStep w none) x).val) - coord o) -
        (coord (w.edges.p x.val) - coord o)‖ = L := by
    rw [sub_sub_sub_cancel_right]
    exact (vector_size (w.edges.p x.val) (w.edges.q x.val)).trans
      (a.length _ _ (B.true_side w x.property))
  have e := Aligned.circuit l (faceStep w none) (fun x => coord (w.edges.p x.val) - coord o)
    a.size ok len (by
      intro x
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
      exact B.clockwise w a.toEquiangular x)
  rw [B.face_count w a.toEquiangular] at e
  exact e

theorem outer_area {A : Subfield ℝ} (l : ℝ →ₗ[A] ℝ)
    (a : Regular H m L) (ok : 2 / (m : ℝ) ∈ allowed A) :
    edgeFace w (value l) none = -((m : ℝ) * (slope (Aligned.step m) / 2 * (l L)^2)) := by
  rw [← shifted_zero]
  exact B.shifted_area w l (0,0) a ok

end Tiling

end
end PolygonDissection.Research.RowGraph
