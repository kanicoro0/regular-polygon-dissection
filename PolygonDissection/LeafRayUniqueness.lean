import PolygonDissection.LeafStraightRuns

/-! Intrinsic maximality on a ray. No subdivision or angle data. -/
namespace PolygonDissection.LeafRayUniqueness
open Set ProblemStatement LeafRigidCorners LeafTrueEdges
open GeometricSubdivision LocalPolygonGeometry
noncomputable section

theorem trueEdge_same_ray (P : Set Plane) (a b c : Plane)
    (hb : trueEdge P a b) (hc : trueEdge P a c)
    (k : ℝ) (hk : 0 < k)
    (hx : c.1-a.1 = k*(b.1-a.1))
    (hy : c.2-a.2 = k*(b.2-a.2)) : b = c := by
  rcases lt_trichotomy k 1 with hlt | he | hgt
  · have hm : c ∈ segment ℝ a b := by
      rw [← SimplePolygonLocal.edgeSet_eq_segment]
      refine ⟨k,⟨hk.le,hlt.le⟩,?_⟩
      apply Prod.ext
      · change a.1+k*(b.1-a.1) = c.1
        linarith
      · change a.2+k*(b.2-a.2) = c.2
        linarith
    rcases hb.2.2.2.2 c hm hc.2.2.1 with h | h
    · exact (hc.1 h.symm).elim
    · exact h.symm
  · rw [he,one_mul] at hx hy
    apply Prod.ext <;> linarith
  · have hm : b ∈ segment ℝ a c := by
      rw [← SimplePolygonLocal.edgeSet_eq_segment]
      refine ⟨1/k,⟨div_nonneg zero_le_one hk.le,(div_le_one hk).mpr hgt.le⟩,?_⟩
      apply Prod.ext
      · change a.1+1/k*(c.1-a.1) = b.1
        rw [hx]
        field_simp [ne_of_gt hk] <;> ring
      · change a.2+1/k*(c.2-a.2) = b.2
        rw [hy]
        field_simp [ne_of_gt hk] <;> ring
    rcases hc.2.2.2.2 b hm hb.2.2.1 with h | h
    · exact (hb.1 h.symm).elim
    · exact h

end
end PolygonDissection.LeafRayUniqueness
