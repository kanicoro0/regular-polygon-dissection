import PolygonDissection.LeafRawPlacement

/-! Local profile data read from the actual raw witnesses. -/
namespace PolygonDissection.LeafRawPlacement.Raw

open Set ProblemStatement GeometricSubdivision CellOwnerWitness CellFaceOrder
open DirectedCells CellKernelCount CellAngularFiber CellAngleAccounting LeafAngleDemand
open LeafActualAngleBridge LeafRealPieces LeafRigidCorners
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A] {Q : Option A → Set Plane} (w : Raw Q)

abbrev budget (corners : Finset Plane) (c : ℤ) (p : Plane) : ℤ :=
  12 - 6 * (degree w.data p : ℤ) - (if p ∈ corners then c else 0)

theorem start_frontier (d : Occurrence w.n w.s) :
    w.data.start d ∈ frontier (Q d.1) := by
  apply (LeafAngleSupply.raw_boundary_rays w.data w.vertices w.boundary w.exactParams d).1
  rw [SimplePolygonLocal.edgeSet_eq_segment]
  exact left_mem_segment ℝ _ _

theorem sector_present (p : Plane) [Fintype (Fiber w.data p)] :
    (trueSectors w.data p).Nonempty ↔ ∃ i : A, trueCorner (Q (some i)) p :=
  trueSectors_nonempty_iff w.data w.cornerEquivalence w.corner_coordinates p

/-- Every old vertex labels a real true-corner position. An actual
VD position omitted from the old graph has zero balance and degree two. -/
theorem old_profile (corners : Finset Plane) (c : ℤ) (hc : 0 < c)
    (p : Plane) [Fintype (Fiber w.data p)] (hp : p ∈ w.vertices)
    (h : (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) =
      (w.budget corners c p : ℝ)) :
    (CellKernelMarking.keep w.data corners p → ∃ i : A, trueCorner (Q (some i)) p) ∧
    ((∃ i : A, trueCorner (Q (some i)) p) → ¬ CellKernelMarking.keep w.data corners p →
      w.budget corners c p = 0 ∧ (trueSectors w.data p).card = 2) := by
  classical
  obtain ⟨d⟩ := w.fiber_nonempty p hp
  have hk := keep_iff_nonzero w.data corners p d c hc h
  constructor
  · intro ho
    apply (w.sector_present p).mp
    by_contra hn
    exact hk.mp ho (by rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp)
  · intro ht ho
    have hz : (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) = 0 :=
      not_ne_iff.mp (fun hne => ho (hk.mpr hne))
    have hdegree : degree w.data p = 2 := by
      rw [← d.property]
      exact CellKernelMarking.keep_degree_two w.data corners d.val (by rwa [d.property])
    have hcount := ordinary_true_degree w.data w.vertices w.size w.distinct w.boundary
      w.intersections w.exactParams w.vertex_mem p hdegree hz
    have hpos := Finset.card_pos.mpr ((w.sector_present p).mpr ht)
    exact ⟨by exact_mod_cast h.symm.trans hz, by omega⟩

/-- If only one piece contains an exterior marked point, its raw
degree is two and its real true-sector count is one. -/
theorem unique_owner_profile (corners : Finset Plane) (c : ℤ) (hc : 0 < c)
    (p : Plane) [Fintype (Fiber w.data p)] (hp : p ∈ w.vertices) (hm : p ∈ corners)
    (i : A) (hclosed : ∀ j : A, IsClosed (Q (some j)))
    (howner : ∀ j : A, p ∈ Q (some j) → j = i)
    (h : (∑ d ∈ trueSectors w.data p, shifted (sectorAngle w.data p d)) =
      (w.budget corners c p : ℝ)) :
    degree w.data p = 2 ∧ (trueSectors w.data p).card = 1 := by
  classical
  have owner (d : Fiber w.data p) : d.val.1 ∈ ({none, some i} : Finset (Option A)) := by
    cases he : d.val.1 with
    | none => simp [he]
    | some j =>
      have hf : p ∈ frontier (Q (some j)) := by
        simpa only [he, d.property] using w.start_frontier d.val
      have hj := howner j ((hclosed j).frontier_subset hf)
      simp [he, hj]
  have inj : Function.Injective (fun d : Fiber w.data p => d.val.1) := by
    intro a b hab
    exact Subtype.ext (same_start_owner w.data a.val b.val (a.property.trans b.property.symm) hab)
  have hi := Fintype.card_le_of_injective (fun d : Fiber w.data p =>
    (⟨d.val.1, owner d⟩ : ↥({none, some i} : Finset (Option A))))
    (fun _ _ he => inj (congrArg Subtype.val he))
  have hcard : Fintype.card (Fiber w.data p) ≤ 2 := by
    rw [Fintype.card_coe] at hi
    simpa using hi
  obtain ⟨d⟩ := w.fiber_nonempty p hp
  have hlo := degree_ge_two w.data p d.val d.property
  have hdegree : degree w.data p = 2 := by
    rw [degree_eq_card, Nat.card_eq_fintype_card] at hlo ⊢
    change 2 ≤ Fintype.card (Fiber w.data p) at hlo
    change Fintype.card (Fiber w.data p) = 2
    omega
  have ht := (w.old_profile corners c hc p hp h).1 (Or.inl hm)
  apply And.intro hdegree
  apply le_antisymm
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    have hne (d : Fiber w.data p) (hd : d ∈ trueSectors w.data p) :
        d.val.1 = some i := by
      have ht := ((mem_trueSectors w.data p d).mp hd).1
      simpa [ht] using owner d
    exact inj ((hne a ha).trans (hne b hb).symm)
  · exact Finset.card_pos.mpr ((w.sector_present p).mpr ht)

end
end PolygonDissection.LeafRawPlacement.Raw

#print axioms PolygonDissection.LeafRawPlacement.Raw.old_profile
#print axioms PolygonDissection.LeafRawPlacement.Raw.unique_owner_profile
