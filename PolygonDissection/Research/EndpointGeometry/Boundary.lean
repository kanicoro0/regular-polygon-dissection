import PolygonDissection.LeafActualCongruence
import Mathlib.Analysis.Convex.Topology

/-! # Boundary or interior along a chord of a convex host -/
namespace PolygonDissection.Research.EndpointGeometry
open Set ProblemStatement LeafActualCongruence

theorem chord_dichotomy {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {H : Set V} (conv : Convex ℝ H)
    {a b : V} (ha : a ∈ H) (hb : b ∈ H) :
    segment ℝ a b ⊆ frontier H ∨ openSegment ℝ a b ⊆ interior H := by
  classical
  by_cases has : ∃ z ∈ segment ℝ a b, z ∈ interior H
  · obtain ⟨z,hz,hi⟩ := has
    rw [segment_eq_image_lineMap] at hz
    exact Or.inr ((openSegment_subset_union a b (image_subset_range _ _ hz)).trans
      (insert_subset_iff.mpr ⟨hi, union_subset (conv.openSegment_self_interior_subset_interior ha hi)
        (conv.openSegment_interior_self_subset_interior hi hb)⟩))
  · exact Or.inl fun z hz => ⟨subset_closure (conv.segment_subset ha hb hz),
      fun hi => has ⟨z,hz,hi⟩⟩

/-- This applies to all actual true edges, including leaves that contain
other owners' vertices in their relative interiors. -/
theorem trueEdge_dichotomy {A X : Type*} {Q : A → Set Plane} (E : EdgeSystem Q X)
    {H : Set Plane} (conv : Convex ℝ H) (closedPieces : ∀ i, IsClosed (Q i))
    (cover : (⋃ i, Q i) = H) (x : X) :
    segment ℝ (E.p x) (E.q x) ⊆ frontier H ∨
      openSegment ℝ (E.p x) (E.q x) ⊆ interior H := by
  have sub : Q (E.owner x) ⊆ H := cover ▸ subset_iUnion Q _
  exact chord_dichotomy conv (sub ((closedPieces _).frontier_subset (E.edge x).2.1.1))
    (sub ((closedPieces _).frontier_subset (E.edge x).2.2.1.1))

/-- The two alternatives are exclusive. A midpoint suffices, even when
the global vertex set contains that midpoint. -/
theorem trueEdge_outer_iff {A X : Type*} {Q : A → Set Plane} (E : EdgeSystem Q X)
    {H : Set Plane} (conv : Convex ℝ H) (closedPieces : ∀ i, IsClosed (Q i))
    (cover : (⋃ i, Q i) = H) (x : X) :
    segment ℝ (E.p x) (E.q x) ⊆ frontier H ↔
      ¬ openSegment ℝ (E.p x) (E.q x) ⊆ interior H := by
  constructor
  · intro edge inside
    have hm : (1/2 : ℝ) • E.p x + (1/2 : ℝ) • E.q x ∈ openSegment ℝ (E.p x) (E.q x) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    exact (edge (openSegment_subset_segment ℝ _ _ hm)).2 (inside hm)
  · exact (trueEdge_dichotomy E conv closedPieces cover x).resolve_right

end PolygonDissection.Research.EndpointGeometry
