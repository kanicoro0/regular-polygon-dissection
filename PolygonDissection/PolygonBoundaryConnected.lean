import PolygonDissection.AffineSectorTransport

open Set
namespace PolygonDissection.PolygonBoundaryConnected
open LocalPolygonGeometry

theorem right_endpoint_mem (a b : ℝ × ℝ) : b ∈ edgeSet a b := by
  refine ⟨1, ⟨zero_le_one,le_refl 1⟩, ?_⟩
  simp [GeometricSubdivision.edgePoint]

theorem edge_preconnected (a b : ℝ × ℝ) : IsPreconnected (edgeSet a b) := by
  apply (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).isPreconnected.image
  exact (((continuous_const.add (continuous_id.mul continuous_const)).prodMk
    (continuous_const.add (continuous_id.mul continuous_const))) :
      Continuous (GeometricSubdivision.edgePoint a b)).continuousOn

/-- The boundary of a finite edge chain is preconnected by shared endpoints. -/
theorem chain_preconnected (v : ℕ → ℝ × ℝ) (n : ℕ) :
    IsPreconnected (⋃ i ∈ Finset.range n, edgeSet (v i) (v (i+1))) := by
  induction n with
  | zero => simpa using (isPreconnected_empty : IsPreconnected (∅ : Set (ℝ × ℝ)))
  | succ n ih =>
    rw [Finset.range_add_one]
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    by_cases hn : n = 0
    · subst n
      simpa using edge_preconnected (v 0) (v 1)
    · apply IsPreconnected.union (v n) (left_endpoint_mem _ _) _ (edge_preconnected _ _) ih
      have hi : n-1 ∈ Finset.range n := Finset.mem_range.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide))
      apply mem_iUnion₂.mpr
      refine ⟨n-1,hi,?_⟩
      have he : n-1+1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)
      rw [he]
      exact right_endpoint_mem _ _

/-- The boundary-connectedness obligation follows directly from its finite
edge-chain presentation. The closing edge may return to the first vertex. -/
theorem boundary_preconnected (P : Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ) (n : ℕ)
    (hboundary : frontier P = ⋃ i ∈ Finset.range n, edgeSet (v i) (v (i+1))) :
    IsPreconnected (frontier P) := by
  rw [hboundary]
  exact chain_preconnected v n

/-- Compactness supplies the proper-interior hypothesis in the plane. -/
theorem compact_interior_ne_univ (P : Set (ℝ × ℝ)) (hP : IsCompact P) :
    interior P ≠ univ := by
  intro h
  have hPu : P = univ := Set.eq_univ_of_univ_subset (by rw [← h]; exact interior_subset)
  exact hP.ne_univ hPu

end PolygonDissection.PolygonBoundaryConnected

#print axioms PolygonDissection.PolygonBoundaryConnected.right_endpoint_mem

#print axioms PolygonDissection.PolygonBoundaryConnected.edge_preconnected

#print axioms PolygonDissection.PolygonBoundaryConnected.chain_preconnected

#print axioms PolygonDissection.PolygonBoundaryConnected.boundary_preconnected

#print axioms PolygonDissection.PolygonBoundaryConnected.compact_interior_ne_univ
