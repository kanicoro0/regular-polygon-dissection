import PolygonDissection.Research.RowGraph.Apex

/-! # Number the host rows by the actual counterclockwise sides

The exterior face runs clockwise. Thus, after removing its gap the
real edges on the row run from vertex i to the next vertex.
-/
namespace PolygonDissection.Research.RowGraph
open Set ProblemStatement LeafRawPlacement LeafCornerOccurrences LeafTruePermutation
open CellOwnerWitness DirectedCells CellAngularFiber EndpointGeometry GeometricSubdivision
open scoped Classical
noncomputable section

open CommonEdgeOwners LeafRigidCorners LeafAngleSupply LeafAngleDemand
open LeafTrueEdges CellOrientation

open RegularHull LeafTrueRuns
namespace Tiling
variable {K : Type*} [Fintype K] {P : K → Set Plane} {m : ℕ} {c a : ℂ}
variable (B : Tiling (polygon c a m) P) (w : Raw (withExterior (polygon c a m) P))
variable (nz : a ≠ 0) (size : 3 ≤ m)
local notation "X" => Corner w.data
local notation "V" => vertex c a m

def sideNumber : Fin m ≃ Side w :=
  (((finRotate m).trans (cornerEquiv c nz size)).trans
    (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => (B.mem_corners w).symm))).trans
    (sideCorners w B).symm

include B nz size
theorem side_p (i : Fin m) :
    w.edges.p (B.sideNumber w nz size i).val = V (ProblemStatement.next i) := by
  rw [← SimplePolygonLocal.rotate_eq_next]
  exact congrArg Subtype.val ((sideCorners w B).apply_symm_apply _)

theorem no_forward (i : Fin m) {s : X} (ext : w.edges.owner s = none)
    (p : w.edges.p s = V i) (q : w.edges.q s = V (ProblemStatement.next i)) : False := by
  have own := (nextTrue_owner _ _).trans ext
  have ang := B.exterior_reflex w (truePerm w.data s).val own (truePerm w.data s).property
  rw [chord_angle,p,q] at ang
  have next := B.true_side w (x := truePerm w.data s) own
  change trueEdge _ (w.edges.q s) _ at next
  rw [q] at next
  rcases neighbors c nz size i next with e|e
  · rw [e,(DirectedAngle.turn_zero_iff _ _).mpr rfl] at ang
    exact lt_asymm Real.pi_pos ang
  rw [e,RegularHull.back] at ang
  change Real.pi < DirectedAngle.turn
    (RegularHull.chord c a (ProblemStatement.next i)) (-RegularHull.chord c a i) at ang
  rw [turn_next c nz size] at ang
  exact (not_lt.mpr (sub_le_self _ (step_range size).1.le)) ang

theorem side_q (i : Fin m) : w.edges.q (B.sideNumber w nz size i).val = V i := by
  have e := (B.sideNumber w nz size i).property
  have h := B.true_side w e
  rw [B.side_p w nz size] at h
  exact (neighbors c nz size i h).resolve_right
    (B.no_forward w nz size _ e (B.side_p w nz size i))

end Tiling

namespace Tiling
variable {K : Type*} [Fintype K] {P : K → Set Plane} {m : ℕ} {H : Set Plane} {L : ℝ}
variable (B : Tiling H P) (w : Raw (withExterior H P))
include B

theorem realizes_side (a : Regular H m L) {p q} (e : trueEdge H p q) :
    ∃ s : Side w, (w.edges.q s.val = p ∧ w.edges.p s.val = q) ∨
      (w.edges.q s.val = q ∧ w.edges.p s.val = p) := by
  obtain ⟨c,b,nz,_,rfl⟩ := (characterization a.size).mp ⟨B.host,B.convex,a⟩
  obtain ⟨i,h⟩ := (adjacent c nz a.size p q).mp e
  refine ⟨B.sideNumber w nz a.size i,?_⟩
  rw [B.side_p,B.side_q]
  exact h.imp (fun t => ⟨t.1.symm,t.2.symm⟩) (fun t => ⟨t.1.symm,t.2.symm⟩)

end Tiling

end
end PolygonDissection.Research.RowGraph
