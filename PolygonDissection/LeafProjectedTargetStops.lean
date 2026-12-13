import PolygonDissection.LeafProjectedArea
import PolygonDissection.LeafRawTargetAngles

/-! The exterior contribution is supported on genuine target corners.
In the square the scalar projection kills every such term separately. -/
namespace PolygonDissection.LeafProjectedArea

open Set ProblemStatement CommonEdgeOwners LeafRawPlacement LeafRawTargetProfile
open CellOwnerWitness CellAngularFiber LeafRigidCorners LeafAngleSupply OrientedArea
open CellProjectedAreaReadout
noncomputable section

variable {A : Type*} [Fintype A] {P : A → Set Plane}

theorem square_stop_iff (s : Raw (withExterior (square 1) P))
    (d : Occurrence s.n s.s) (he : d.1 = none) :
    trueCorner (withExterior (square 1) P d.1) (s.data.start d) ↔
      s.data.start d ∈ squareCorners := by
  classical
  let p := s.data.start d
  have hX := TargetSimpleSquare.simple_unit_square
  have hEx := exterior_data _ hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hDis : Disjoint (square 1) (interior (withExterior (square 1) P none)) := by
    change Disjoint _ (interior ((interior (square 1))ᶜ))
    rw [hEx.1]
    exact disjoint_compl_right
  have hConv : Convex ℝ (square 1) := by
    rw [TargetSimpleSquare.square_eq_prod]
    exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have ha := TargetActualAngle.raw_square_angle s.data s.vertices s.boundary s.exactParams
    hEx.2.2 hDis hX.1.isClosed hConv p ⟨d,rfl⟩ he
  change rawAngle s.data d = _ at ha
  have hn := flat_iff s.data s.vertices s.size s.distinct s.boundary s.intersections
    s.exactParams s.vertex_mem d
  rw [ha] at hn
  by_cases hm : p ∈ squareCorners
  · have hh := (mem_squareCorners p).mp hm
    simp only [if_pos hh] at hn
    refine ⟨fun _ => hm, fun _ => ?_⟩
    by_contra ht
    have hf := hn.mp ht
    linarith [Real.pi_pos]
  · have hh : ¬ TargetSideSupport.SquareCorner p := fun h => hm ((mem_squareCorners p).mpr h)
    simp only [if_neg hh] at hn
    have hflat := hn.mpr (by ring)
    exact ⟨fun ht => (hflat ht).elim, fun ht => (hm ht).elim⟩

theorem triangle_stop_iff (t : Raw (withExterior (triangle unitAreaSide) P))
    (d : Occurrence t.n t.s) (he : d.1 = none) :
    trueCorner (withExterior (triangle unitAreaSide) P d.1) (t.data.start d) ↔
      t.data.start d ∈ triangleCorners := by
  classical
  let p := t.data.start d
  have hX := TargetSimpleTriangle.simple_triangle _ unit_side_pos
  have hEx := exterior_data _ hX.1.isClosed
    (SimplePolygonLocal.simple_polygon_regular_closed _ hX)
  have hDis : Disjoint (triangle unitAreaSide) (interior (withExterior (triangle unitAreaSide) P none)) := by
    change Disjoint _ (interior ((interior (triangle unitAreaSide))ᶜ))
    rw [hEx.1]
    exact disjoint_compl_right
  have ha := TargetActualAngle.raw_triangle_angle t.data t.vertices _ unit_side_pos
    t.boundary t.exactParams hEx.2.2 hDis p ⟨d,rfl⟩ he
  change rawAngle t.data d = _ at ha
  have hn := flat_iff t.data t.vertices t.size t.distinct t.boundary t.intersections
    t.exactParams t.vertex_mem d
  rw [ha] at hn
  by_cases hm : p ∈ triangleCorners
  · have hh := (mem_triangleCorners p).mp hm
    simp only [if_pos hh] at hn
    refine ⟨fun _ => hm, fun _ => ?_⟩
    by_contra ht
    have hf := hn.mp ht
    linarith [Real.pi_pos]
  · have hh : ¬ ∃ i : Fin 3, p = TargetCornerOwnership.corner unitAreaSide i :=
      fun h => hm ((mem_triangleCorners p).mpr h)
    simp only [if_neg hh] at hn
    have hflat := hn.mpr (by ring)
    exact ⟨fun ht => (hflat ht).elim, fun ht => (hm ht).elim⟩

theorem square_stop_wedge_zero (s : Raw (withExterior (square 1) P))
    (K : Subfield ℝ) (ℓ : ℝ →ₗ[K] K) (h1 : ℓ 1 = 0)
    (d : Occurrence s.n s.s) (he : d.1 = none)
    (ht : trueCorner (withExterior (square 1) P d.1) (s.data.start d)) (q : Plane) :
    wedge (project K ℓ (s.data.start d)) (project K ℓ q) = 0 := by
  obtain ⟨hx,hy⟩ := (mem_squareCorners _).mp ((square_stop_iff s d he).mp ht)
  obtain hx|hx := hx <;> obtain hy|hy := hy <;> simp [project,wedge,hx,hy,h1]

end
end PolygonDissection.LeafProjectedArea

#print axioms PolygonDissection.LeafProjectedArea.triangle_stop_iff
#print axioms PolygonDissection.LeafProjectedArea.square_stop_wedge_zero
