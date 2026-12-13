import PolygonDissection.LeafCornerOccurrences

/-! A complete overlap needs only one point outside the common vertices
for owner uniqueness. No transport of a straight germ along the entire
true edge is needed in this argument. -/
namespace PolygonDissection.LeafOverlapGeometry
open Set ProblemStatement LeafTrueEdges LeafCornerOccurrences
open CellOwnerWitness DirectedCells GeometricSubdivision
noncomputable section

theorem segment_avoids_finite (V : Finset Plane) (a b : Plane) (hab : a ≠ b) :
    ∃ p ∈ segment ℝ a b, p ∉ V := by
  classical
  by_contra h
  have hsub : edgePoint a b '' Ioo (0 : ℝ) 1 ⊆ (V : Set Plane) := by
    rintro p ⟨t,ht,rfl⟩
    by_contra hn
    apply h
    refine ⟨edgePoint a b t,?_,hn⟩
    rw [← SimplePolygonLocal.edgeSet_eq_segment]
    exact ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
  have hf : (edgePoint a b '' Ioo (0 : ℝ) 1).Finite := V.finite_toSet.subset hsub
  have hi : (Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  exact hi (hf.of_finite_image (edgePoint_injective a b hab).injOn)

variable {A : Type*} {n : A → ℕ} {v : ∀ i, Fin (n i) → Plane}
  {s : ∀ i, Fin (n i) → Finset ℝ} {Q : A → Set Plane}
variable (D : Data n v s Q)

/-- Oriented true edges indexed by their outgoing true corner.
The terminal corner will be supplied by the true-face interval. -/
theorem opposite_owner_unique (V : Finset Plane)
    (hc : ∀ i, IsClosed (Q i))
    (htwo : ∀ x ∉ V, ∀ i j k, i ≠ j → x ∈ Q i → x ∈ Q j →
      x ∈ Q k → k = i ∨ k = j)
    (q : Corner D → Plane)
    (he : ∀ d, trueEdge (Q d.val.1) (D.start d.val) (q d))
    (a b c : Corner D)
    (hab : a.val.1 ≠ b.val.1) (hac : a.val.1 ≠ c.val.1)
    (hb : D.start b.val = q a ∧ q b = D.start a.val)
    (hc' : D.start c.val = q a ∧ q c = D.start a.val) :
    b = c := by
  obtain ⟨x,hx,hxV⟩ := segment_avoids_finite V (D.start a.val) (q a) (he a).1
  have hxA : x ∈ frontier (Q a.val.1) := (he a).2.2.2.1 hx
  have hxB : x ∈ frontier (Q b.val.1) := by
    apply (he b).2.2.2.1
    rw [hb.1,hb.2,segment_symm]
    exact hx
  have hxC : x ∈ frontier (Q c.val.1) := by
    apply (he c).2.2.2.1
    rw [hc'.1,hc'.2,segment_symm]
    exact hx
  rw [(hc _).frontier_eq] at hxA hxB hxC
  have ho := htwo x hxV _ _ _ hab hxA.1 hxB.1 hxC.1
  apply Subtype.ext
  exact LeafRawBridge.raw_owner_start_injective D b.val c.val
    ((ho.resolve_left hac.symm).symm) (hb.1.trans hc'.1.symm)

end
end PolygonDissection.LeafOverlapGeometry
