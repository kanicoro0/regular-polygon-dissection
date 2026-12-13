import PolygonDissection.GeometricSubdivision

open Set
namespace PolygonDissection.ExactEdgeSubdivision
open GeometricSubdivision
noncomputable section

/-- Exact finite preimage on the closed parameter interval, including the
reverse implication needed to prevent artificial geometric vertices. -/
theorem exact_parameters {E : Type*} [DecidableEq E] (V : Finset E)
    (e : ℝ → E) (p : E → ℝ) (hp : Function.LeftInverse p e) :
    ∃ s : Finset ℝ, ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ e t ∈ V := by
  classical
  let s := (V.filter (fun z => e (p z) = z ∧ 0 ≤ p z ∧ p z ≤ 1)).image p
  refine ⟨s,?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hzV,he,h0,h1⟩ := Finset.mem_filter.mp hz
    exact ⟨h0,h1,he.symm ▸ hzV⟩
  · rintro ⟨h0,h1,ht⟩
    apply Finset.mem_image.mpr
    refine ⟨e t,Finset.mem_filter.mpr ⟨ht,?_,?_,?_⟩,hp t⟩
    · exact congrArg e (hp t)
    · simpa only [hp t] using h0
    · simpa only [hp t] using h1

theorem plane_exact_parameters (V : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) (hab : a ≠ b) :
    ∃ s : Finset ℝ, ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ edgePoint a b t ∈ V := by
  classical
  by_cases h : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h h2)
    exact exact_parameters V (edgePoint a b) (fun p => (p.2-a.2)/(b.2-a.2))
      (fun t => affine_parameter a.2 b.2 t h2)
  · exact exact_parameters V (edgePoint a b) (fun p => (p.1-a.1)/(b.1-a.1))
      (fun t => affine_parameter a.1 b.1 t h)

/-- Every point of the entire closed interval belongs to a consecutive cell,
including the final endpoint. -/
theorem closed_cell_cover (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ u ∈ s, ∃ v ∈ s, u ≤ t ∧ t ≤ v ∧ u < v ∧
      ∀ w ∈ s, ¬ (u < w ∧ w < v) := by
  classical
  by_cases h : t < 1
  · obtain ⟨u,hu,v,hv,hut,htv,huv,hc⟩ := exists_consecutive_cell s h0 h1 t ht0 h
    exact ⟨u,hu,v,hv,hut,htv.le,huv,hc⟩
  have ht : t = 1 := le_antisymm ht1 (le_of_not_gt h)
  subst t
  let lower := s.filter (fun x => x < 1)
  have hn : lower.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,zero_lt_one⟩⟩
  let u := lower.max' hn
  have hu := Finset.mem_filter.mp (Finset.max'_mem lower hn)
  refine ⟨u,hu.1,1,h1,hu.2.le,le_refl 1,hu.2,?_⟩
  intro w hw hbetween
  exact (not_lt_of_ge (Finset.le_max' lower w (Finset.mem_filter.mpr ⟨hw,hbetween.2⟩))) hbetween.1

/-- This supplies exact endpoints and cells directly from finite geometric
vertices. The input contains neither a sorted list nor a subdivision certificate. -/
theorem plane_subdivision (V : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) (hab : a ≠ b)
    (ha : a ∈ V) (hb : b ∈ V) :
    ∃ s : Finset ℝ, (∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ edgePoint a b t ∈ V) ∧
      ∀ t, 0 ≤ t → t ≤ 1 → ∃ u ∈ s, ∃ v ∈ s,
        u ≤ t ∧ t ≤ v ∧ u < v ∧ (∀ w ∈ s, ¬ (u < w ∧ w < v)) := by
  obtain ⟨s,hs⟩ := plane_exact_parameters V a b hab
  have h0 : 0 ∈ s := (hs 0).mpr ⟨le_refl 0,zero_le_one,by simpa [edgePoint] using ha⟩
  have h1 : 1 ∈ s := (hs 1).mpr ⟨zero_le_one,le_refl 1,by simpa [edgePoint] using hb⟩
  exact ⟨s,hs,fun t ht0 ht1 => closed_cell_cover s h0 h1 t ht0 ht1⟩

/-- The cells have geometric endpoints and no specified vertex in their open
interior. This is the exact interface used for common boundary refinement. -/
theorem plane_subdivision_no_interior_vertex (V : Finset (ℝ × ℝ)) (a b : ℝ × ℝ)
    (hab : a ≠ b) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ s : Finset ℝ, (∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ edgePoint a b t ∈ V) ∧
      ∀ t, 0 ≤ t → t ≤ 1 → ∃ u ∈ s, ∃ v ∈ s,
        u ≤ t ∧ t ≤ v ∧ u < v ∧
          ∀ w, u < w → w < v → edgePoint a b w ∉ V := by
  obtain ⟨s,hs,hcells⟩ := plane_subdivision V a b hab ha hb
  refine ⟨s,hs,?_⟩
  intro t ht0 ht1
  obtain ⟨u,hu,v,hv,hut,htv,huv,hgap⟩ := hcells t ht0 ht1
  refine ⟨u,hu,v,hv,hut,htv,huv,?_⟩
  intro w huw hwv hwV
  have hu0 := ((hs u).mp hu).1
  have hv1 := ((hs v).mp hv).2.1
  exact hgap w ((hs w).mpr ⟨le_of_lt (lt_of_le_of_lt hu0 huw),
    le_of_lt (lt_of_lt_of_le hwv hv1),hwV⟩) ⟨huw,hwv⟩

end
end PolygonDissection.ExactEdgeSubdivision

#print axioms PolygonDissection.ExactEdgeSubdivision.exact_parameters

#print axioms PolygonDissection.ExactEdgeSubdivision.plane_exact_parameters

#print axioms PolygonDissection.ExactEdgeSubdivision.closed_cell_cover

#print axioms PolygonDissection.ExactEdgeSubdivision.plane_subdivision

#print axioms PolygonDissection.ExactEdgeSubdivision.plane_subdivision_no_interior_vertex
