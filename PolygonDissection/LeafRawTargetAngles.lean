import PolygonDissection.LeafRawTargetProfile
import PolygonDissection.LeafRawStopsProfile

namespace PolygonDissection.LeafRawTargetProfile

open Set ProblemStatement CommonEdgeOwners LeafRawPlacement
open CellAngularFiber CellKernelCount CellKernelMarking LeafAngleDemand
noncomputable section

variable {A : Type*} [Fintype A] {P : A → Set Plane}

/-- The corner test in the exterior-angle calculation is the
same test used by the old vertex and the VD budget. -/
theorem triangle_exterior_angle (t : Raw (withExterior (triangle unitAreaSide) P))
    (p : Plane) (e : Fiber t.data p) (he : e.val.1 = none) :
    sectorAngle t.data p e = (if p ∈ triangleCorners then 10 else 6)*(Real.pi/6) := by
  classical
  have hX := TargetSimpleTriangle.simple_triangle _ unit_side_pos
  have hext := exterior_data _ hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hdisX : Disjoint (triangle unitAreaSide)
      (interior (withExterior (triangle unitAreaSide) P none)) := by
    change Disjoint _ (interior ((interior (triangle unitAreaSide))ᶜ))
    rw [hext.1]
    exact disjoint_compl_right
  have h := TargetActualAngle.raw_triangle_angle t.data t.vertices _ unit_side_pos
    t.boundary t.exactParams hext.2.2 hdisX p e he
  simpa only [mem_triangleCorners] using h

theorem triangle_exterior_sector (t : Raw (withExterior (triangle unitAreaSide) P))
    (p : Plane) (e : Fiber t.data p) (he : e.val.1 = none) :
    Real.pi ≤ sectorAngle t.data p e ∧
      (p ∈ triangleCorners → Real.pi < sectorAngle t.data p e) := by
  classical
  rw [triangle_exterior_angle t p e he]
  by_cases hm : p ∈ triangleCorners
  · rw [if_pos hm]; exact ⟨by linarith [Real.pi_pos],fun _ => by linarith [Real.pi_pos]⟩
  · rw [if_neg hm]; exact ⟨by linarith,fun h => (hm h).elim⟩

theorem square_exterior_angle (s : Raw (withExterior (square 1) P))
    (p : Plane) (e : Fiber s.data p) (he : e.val.1 = none) :
    sectorAngle s.data p e = (if p ∈ squareCorners then 9 else 6)*(Real.pi/6) := by
  classical
  have hX := TargetSimpleSquare.simple_unit_square
  have hext := exterior_data _ hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hdisX : Disjoint (square 1) (interior (withExterior (square 1) P none)) := by
    change Disjoint _ (interior ((interior (square 1))ᶜ))
    rw [hext.1]
    exact disjoint_compl_right
  have hconv : Convex ℝ (square 1) := by
    rw [TargetSimpleSquare.square_eq_prod]
    exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have h := TargetActualAngle.raw_square_angle s.data s.vertices s.boundary s.exactParams
    hext.2.2 hdisX hX.1.isClosed hconv p e he
  simpa only [mem_squareCorners] using h

theorem square_exterior_sector (s : Raw (withExterior (square 1) P))
    (p : Plane) (e : Fiber s.data p) (he : e.val.1 = none) :
    Real.pi ≤ sectorAngle s.data p e ∧
      (p ∈ squareCorners → Real.pi < sectorAngle s.data p e) := by
  classical
  rw [square_exterior_angle s p e he]
  by_cases hm : p ∈ squareCorners
  · rw [if_pos hm]; exact ⟨by linarith [Real.pi_pos],fun _ => by linarith [Real.pi_pos]⟩
  · rw [if_neg hm]; exact ⟨by linarith,fun h => (hm h).elim⟩

end
end PolygonDissection.LeafRawTargetProfile

#print axioms PolygonDissection.LeafRawTargetProfile.triangle_exterior_sector
#print axioms PolygonDissection.LeafRawTargetProfile.square_exterior_sector
