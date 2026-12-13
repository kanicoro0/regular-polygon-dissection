import PolygonDissection.LeafRawKernelProfile
import PolygonDissection.LeafRawPair
import PolygonDissection.CellKernelCornerBridge

namespace PolygonDissection.LeafRawTargetProfile

open Set ProblemStatement CommonEdgeOwners TargetCornerOwnership TargetCornerGeometry
open LeafRawPlacement CellKernelCount CellAngularFiber CellKernelMarking
open LeafAngleDemand CellAngleAccounting CellOwnerWitness GeometricSubdivision
open scoped BigOperators
noncomputable section

theorem unit_side_pos : 0 < unitAreaSide := by
  unfold unitAreaSide
  exact div_pos (by norm_num) (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num)))

def triangleCorners : Finset Plane := by
  classical
  exact Finset.univ.image (corner unitAreaSide)

def squareCorners : Finset Plane := by
  classical
  exact Finset.univ.image TargetSimpleSquare.corners

theorem mem_triangleCorners (p : Plane) :
    p ∈ triangleCorners ↔ ∃ i : Fin 3, p = corner unitAreaSide i := by
  classical
  simp only [triangleCorners, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem mem_squareCorners (p : Plane) :
    p ∈ squareCorners ↔ TargetSideSupport.SquareCorner p := by
  classical
  simp only [squareCorners, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [TargetSimpleSquare.corners, TargetSideSupport.SquareCorner]
  · rintro ⟨hx,hy⟩
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact ⟨0,Prod.ext hx.symm hy.symm⟩
    · exact ⟨3,Prod.ext hx.symm hy.symm⟩
    · exact ⟨1,Prod.ext hx.symm hy.symm⟩
    · exact ⟨2,Prod.ext hx.symm hy.symm⟩

theorem triangle_corner_injective : Function.Injective (corner unitAreaSide) := by
  intro i j he
  by_contra hn
  have h := corner_dist unitAreaSide i j hn
  rw [he] at h
  simp [sqDist] at h
  linarith [normalized_side_sq_gt_two]

theorem triangleCorners_card : triangleCorners.card = 3 := by
  classical
  rw [triangleCorners, Finset.card_image_of_injective _ triangle_corner_injective]
  simp

theorem squareCorners_card : squareCorners.card = 4 := by
  classical
  have h : Function.Injective TargetSimpleSquare.corners := by
    intro i j he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    fin_cases i <;> fin_cases j <;> norm_num [TargetSimpleSquare.corners] at h₁ h₂ ⊢
  rw [squareCorners, Finset.card_image_of_injective _ h]
  simp

variable {A : Type*} [Fintype A] {P : A → Set Plane}

theorem triangle_corner_raw (t : Raw (withExterior (triangle unitAreaSide) P))
    (p : Plane) (h : p ∈ triangleCorners) : p ∈ t.vertices ∧ onExterior t.data p := by
  obtain ⟨i,rfl⟩ := (mem_triangleCorners p).mp h
  exact CellKernelCornerBridge.extreme_on_exterior _ P t.data t.vertices
    t.boundary t.exactParams t.vertex_mem (TargetSimpleTriangle.simple_triangle _ unit_side_pos)
    _ (triangle_corner_frontier unit_side_pos i) (triangle_corner_extreme unit_side_pos i)

theorem square_corner_raw (s : Raw (withExterior (square 1) P))
    (p : Plane) (h : p ∈ squareCorners) : p ∈ s.vertices ∧ onExterior s.data p := by
  obtain ⟨hx,hy⟩ := (mem_squareCorners p).mp h
  exact CellKernelCornerBridge.extreme_on_exterior (square 1) P s.data s.vertices
    s.boundary s.exactParams s.vertex_mem TargetSimpleSquare.simple_unit_square
    p (square_corner_frontier (by norm_num) p hx hy) (square_extreme 1 p hx hy)

theorem triangle_budget (t : Raw (withExterior (triangle unitAreaSide) P))
    (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = triangle unitAreaSide)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (p : Plane) [Fintype (Fiber t.data p)] (hp : p ∈ t.vertices) :
    (∑ d ∈ trueSectors t.data p, shifted (sectorAngle t.data p d)) =
      (t.budget triangleCorners 4 p : ℝ) := by
  classical
  simpa only [Raw.budget, decide_eq_true_eq] using
    Raw.triangle_budget _ unit_side_pos t (TargetSimpleTriangle.simple_triangle _ unit_side_pos)
      hP hcover hdis p hp (decide (p ∈ triangleCorners))
      (by simpa only [decide_eq_true_eq] using mem_triangleCorners p)

theorem square_budget (s : Raw (withExterior (square 1) P))
    (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = square 1)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (p : Plane) [Fintype (Fiber s.data p)] (hp : p ∈ s.vertices) :
    (∑ d ∈ trueSectors s.data p, shifted (sectorAngle s.data p d)) =
      (s.budget squareCorners 3 p : ℝ) := by
  classical
  simpa only [Raw.budget, decide_eq_true_eq] using
    Raw.square_budget s TargetSimpleSquare.simple_unit_square hP hcover hdis p hp
      (decide (p ∈ squareCorners))
      (by simpa only [decide_eq_true_eq] using mem_squareCorners p)

/-- At a corner of the actual triangle placement the metric
one-owner theorem supplies the raw profile. -/
theorem triangle_corner_profile {P : Fin 3 → Set Plane}
    (t : Raw (withExterior (triangle unitAreaSide) P))
    (hP : ∀ i, SimplePolygon (P i))
    (hcover : (⋃ i, P i) = triangle unitAreaSide)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (f : Fin 3 → RigidMotion) (hs : (⋃ i, (f i).toEquiv '' P i) = square 1)
    (p : Plane) [Fintype (Fiber t.data p)] (hp : p ∈ triangleCorners) :
    degree t.data p = 2 ∧ (trueSectors t.data p).card = 1 := by
  have hv := (triangle_corner_raw t p hp).1
  obtain ⟨i,hi⟩ := (mem_triangleCorners p).mp hp
  obtain ⟨_, e, he⟩ := corner_owners (by omega) P f hcover hs
  exact t.unique_owner_profile triangleCorners 4 (by norm_num) p hv hp (e i)
    (fun j => (hP j).1.isClosed) (fun j hj => ((he i j).mp (hi ▸ hj)).symm)
    (triangle_budget t hP hcover hdis p hv)

end
end PolygonDissection.LeafRawTargetProfile

#print axioms PolygonDissection.LeafRawTargetProfile.triangle_corner_profile
#print axioms PolygonDissection.LeafRawTargetProfile.square_corner_raw
