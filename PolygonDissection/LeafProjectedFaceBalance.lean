import PolygonDissection.LeafProjectedTriangleArea
import PolygonDissection.ProjectedCyclicCongruence

/-! Projected area indexed by the owners and true corners of the actual
subdivision. An unsplit dart never needs a direction over the base field. -/
namespace PolygonDissection.LeafProjectedArea

open Set ProblemStatement OrientedArea LeafRawPlacement LeafRigidCorners CommonEdgeOwners
open CellOwnerWitness LeafCornerOccurrences LeafTrueRuns LeafTruePermutation CellProjectedAreaReadout
open scoped BigOperators Classical
noncomputable section

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane}
variable (w : Raw Q) (K : Subfield ℝ) (ℓ : ℝ →ₗ[K] K)

abbrev FaceStops (i : Option A) := {d : Corner w.data // d.val.1 = i}

def faceValue (i : Option A) : K := by
  classical
  exact ∑ d : FaceStops w i, wedge (project K ℓ (w.data.start d.val.val))
    (project K ℓ (w.data.start (nextTrue w.data d.val).val))

def SkipDirections : Prop :=
  ∀ a : Occurrence w.n w.s,
    ¬ trueCorner (Q (w.data.phi a).1) (w.data.start (w.data.phi a)) →
    ∃ v : Point K, ∃ t : ℝ,
      (w.data.finish a).1 - (w.data.start a).1 = (v.1 : ℝ) * t ∧
      (w.data.finish a).2 - (w.data.start a).2 = (v.2 : ℝ) * t

theorem face_balance (hd : SkipDirections w K) :
    faceValue w K ℓ none + ∑ i, faceValue w K ℓ (some i) = 0 := by
  classical
  let R := fun i p => trueCorner (Q i) p
  let raw (a : Occurrence w.n w.s) := wedge (project K ℓ (w.data.start a))
    (project K ℓ (firstFinish w.data R (true_owner_hits w) a))
  let value (a : Corner w.data) := wedge (project K ℓ (w.data.start a.val))
    (project K ℓ (w.data.start (nextTrue w.data a).val))
  have he (a : Corner w.data) : value a = raw a.val := by
    simp only [raw,value,finish_at_true_corner w.data R (true_owner_hits w) a rfl]
  have hs := true_stop_sum_zero_of_skips K ℓ w hd
  rw [← Fintype.sum_option]
  change (∑ i, ∑ d : FaceStops w i, value d.val) = 0
  rw [Fintype.sum_fiberwise (fun a : Corner w.data => a.val.1) value]
  simp_rw [he]
  let ends := Finset.univ.filter (fun a : Occurrence w.n w.s => R a.1 (w.data.start a))
  rw [← Finset.sum_subtype ends (fun a => by simp [ends,R]) raw, Finset.sum_filter]
  exact hs

variable {P U : A → Set Plane}
variable (t : Raw (withExterior (triangle unitAreaSide) P))
variable (s : Raw (withExterior (square 1) U))

/-- A common orientation convention may differ between the placements.
Only the sum over the interiors is compared. -/
theorem impossible_of_balanced_faces
    (hT : faceValue t K ℓ none + ∑ i, faceValue t K ℓ (some i) = 0)
    (hS : faceValue s K ℓ none + ∑ i, faceValue s K ℓ (some i) = 0)
    (h1 : ℓ 1 = 0) (ha : ℓ unitAreaSide = 1) (u : K) (hu : (u : ℝ) = Real.sqrt 3)
    (scale : K) (hpieces : ∀ i : A,
      faceValue t K ℓ (some i) = scale * faceValue s K ℓ (some i)) : False := by
  classical
  have hz : faceValue s K ℓ none = 0 :=
    Finset.sum_eq_zero (fun d _ => square_stop_wedge_zero s K ℓ h1 d.val.val
      d.property d.val.property _)
  rw [hz,zero_add] at hS
  simp_rw [hpieces] at hT
  rw [← Finset.mul_sum,hS,mul_zero,add_zero] at hT
  exact triangle_projected_exterior_ne_zero t K ℓ u hu ha hT

theorem impossible_of_face_transport
    (ht : SkipDirections t K) (hs : SkipDirections s K)
    (h1 : ℓ 1 = 0) (ha : ℓ unitAreaSide = 1) (u : K) (hu : (u : ℝ) = Real.sqrt 3)
    (scale : K) (hpieces : ∀ i : A,
      faceValue t K ℓ (some i) = scale * faceValue s K ℓ (some i)) : False :=
  impossible_of_balanced_faces K ℓ t s (face_balance t K ℓ ht) (face_balance s K ℓ hs)
    h1 ha u hu scale hpieces

end
end PolygonDissection.LeafProjectedArea

#print axioms PolygonDissection.LeafProjectedArea.impossible_of_face_transport
