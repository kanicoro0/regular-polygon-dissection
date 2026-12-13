import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

namespace PolygonDissection.GeometricSubdivision

/-- Every parameter below the final endpoint lies in a consecutive closed cell.
The finite set may have arbitrary cardinality and arbitrary real elements. -/
theorem exists_consecutive_cell (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ u ∈ s, ∃ v ∈ s, u ≤ t ∧ t < v ∧ u < v ∧
      ∀ w ∈ s, ¬ (u < w ∧ w < v) := by
  classical
  let lower := s.filter (fun x => x ≤ t)
  have hl : lower.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, ht0⟩⟩
  let u := lower.max' hl
  have hu := Finset.mem_filter.mp (Finset.max'_mem lower hl)
  let upper := s.filter (fun x => u < x)
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 ht1
  have hr : upper.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1, hu1⟩⟩
  let v := upper.min' hr
  have hv := Finset.mem_filter.mp (Finset.min'_mem upper hr)
  have htv : t < v := by
    by_contra h
    have hvlow : v ∈ lower := Finset.mem_filter.mpr ⟨hv.1, le_of_not_gt h⟩
    have := Finset.le_max' lower v hvlow
    exact (not_lt_of_ge this) hv.2
  refine ⟨u, hu.1, v, hv.1, hu.2, htv, hv.2, ?_⟩
  intro w hw between
  have hwup : w ∈ upper := Finset.mem_filter.mpr ⟨hw, between.1⟩
  exact (not_lt_of_ge (Finset.min'_le upper w hwup)) between.2

/-- Two distinct consecutive cells have disjoint open interiors. -/
theorem consecutive_interiors_disjoint (s : Finset ℝ)
    {u v x y : ℝ} (hu : u ∈ s) (hv : v ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    (huv : u < v) (hxy : x < y)
    (hc : ∀ w ∈ s, ¬ (u < w ∧ w < v))
    (hd : ∀ w ∈ s, ¬ (x < w ∧ w < y))
    (hne : (u, v) ≠ (x, y)) :
    ¬ ∃ t : ℝ, u < t ∧ t < v ∧ x < t ∧ t < y := by
  rintro ⟨t, hut, htv, hxt, hty⟩
  have hux : u = x := by
    rcases lt_trichotomy u x with h | h | h
    · exact False.elim (hc x hx ⟨h, lt_trans hxt htv⟩)
    · exact h
    · exact False.elim (hd u hu ⟨h, lt_trans hut hty⟩)
  subst x
  have hvy : v = y := by
    rcases lt_trichotomy v y with h | h | h
    · exact False.elim (hd v hv ⟨huv, h⟩)
    · exact h
    · exact False.elim (hc y hy ⟨hxy, h⟩)
  exact hne (by simp [hvy])

/-- A nonzero coordinate gives a unique parameter on every nondegenerate edge. -/
theorem affine_parameter (a b t : ℝ) (hab : a ≠ b) :
    ((a + t * (b-a)) - a) / (b-a) = t := by
  have h : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp

/-- Pull a finite collection of geometric vertices back to one edge.
The left inverse is constructed by `affine_parameter` on a nonzero coordinate. -/
theorem finite_edge_parameters {E : Type*} [DecidableEq E]
    (vertices : Finset E) (edge : ℝ → E) (parameter : E → ℝ)
    (leftInverse : Function.LeftInverse parameter edge) :
    ∃ s : Finset ℝ, 0 ∈ s ∧ 1 ∈ s ∧
      ∀ t : ℝ, edge t ∈ vertices → t ∈ s := by
  classical
  refine ⟨insert 0 (insert 1 ((vertices.filter (fun p => edge (parameter p) = p)).image parameter)), by simp, by simp, ?_⟩
  intro t ht
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨edge t,
    Finset.mem_filter.mpr ⟨ht, congrArg edge (leftInverse t)⟩, leftInverse t⟩

/-- Finite geometric vertices supply consecutive cells on an edge, without
assuming a precomputed sorted list or a uniform bound on its length. -/
theorem edge_subdivision_exists {E : Type*} [DecidableEq E]
    (vertices : Finset E) (edge : ℝ → E) (parameter : E → ℝ)
    (leftInverse : Function.LeftInverse parameter edge) :
    ∃ s : Finset ℝ, (∀ t, edge t ∈ vertices → t ∈ s) ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        ∃ u ∈ s, ∃ v ∈ s, u ≤ t ∧ t < v ∧ u < v ∧
          ∀ w ∈ s, ¬ (u < w ∧ w < v) := by
  obtain ⟨s, h0, h1, hs⟩ := finite_edge_parameters vertices edge parameter leftInverse
  exact ⟨s, hs, fun t ht0 ht1 => exists_consecutive_cell s h0 h1 t ht0 ht1⟩

def edgePoint (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (a.1 + t * (b.1-a.1), a.2 + t * (b.2-a.2))

/-- A subdivision exists directly from arbitrary finite plane vertices and two
 distinct endpoints. No incidence certificate is assumed. -/
theorem plane_edge_subdivision_exists (vertices : Finset (ℝ × ℝ))
    (a b : ℝ × ℝ) (hab : a ≠ b) :
    ∃ s : Finset ℝ, (∀ t, edgePoint a b t ∈ vertices → t ∈ s) ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        ∃ u ∈ s, ∃ v ∈ s, u ≤ t ∧ t < v ∧ u < v ∧
          ∀ w ∈ s, ¬ (u < w ∧ w < v) := by
  classical
  by_cases h : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := by
      intro h2
      exact hab (Prod.ext h h2)
    exact edge_subdivision_exists vertices (edgePoint a b)
      (fun p => (p.2-a.2)/(b.2-a.2))
      (fun t => affine_parameter a.2 b.2 t h2)
  · exact edge_subdivision_exists vertices (edgePoint a b)
      (fun p => (p.1-a.1)/(b.1-a.1))
      (fun t => affine_parameter a.1 b.1 t h)

/-- The cell supplied above stays inside the original segment. -/
theorem consecutive_cell_bounds (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    {u v t : ℝ} (hut : u ≤ t) (htv : t < v) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hc : ∀ w ∈ s, ¬ (u < w ∧ w < v)) : 0 ≤ u ∧ v ≤ 1 := by
  constructor
  · by_contra h
    exact hc 0 h0 ⟨lt_of_not_ge h, lt_of_le_of_lt ht0 htv⟩
  · by_contra h
    exact hc 1 h1 ⟨lt_of_le_of_lt hut ht1, lt_of_not_ge h⟩

end PolygonDissection.GeometricSubdivision

#print axioms PolygonDissection.GeometricSubdivision.exists_consecutive_cell
#print axioms PolygonDissection.GeometricSubdivision.consecutive_interiors_disjoint

#print axioms PolygonDissection.GeometricSubdivision.affine_parameter
#print axioms PolygonDissection.GeometricSubdivision.finite_edge_parameters
#print axioms PolygonDissection.GeometricSubdivision.edge_subdivision_exists

#print axioms PolygonDissection.GeometricSubdivision.plane_edge_subdivision_exists

#print axioms PolygonDissection.GeometricSubdivision.consecutive_cell_bounds
