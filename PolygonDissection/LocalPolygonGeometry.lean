import PolygonDissection.GeometricSubdivision
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Connected.Basic

open Set

namespace PolygonDissection.LocalPolygonGeometry

/-- The affine closed segment, with both endpoints included. -/
def edgeSet (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  GeometricSubdivision.edgePoint a b '' Icc 0 1

theorem edgeSet_isCompact (a b : ℝ × ℝ) : IsCompact (edgeSet a b) := by
  apply isCompact_Icc.image
  exact (continuous_const.add (continuous_id.mul continuous_const)).prodMk
    (continuous_const.add (continuous_id.mul continuous_const))

theorem edgeSet_isClosed (a b : ℝ × ℝ) : IsClosed (edgeSet a b) :=
  (edgeSet_isCompact a b).isClosed

/-- A single common neighborhood removes all members of a finite closed family
which do not contain the point. The incident subfamily is computed from membership. -/
theorem finite_closed_localization {X I : Type*} [TopologicalSpace X]
    (s : Finset I) (K : I → Set X) (hK : ∀ i ∈ s, IsClosed (K i)) (p : X) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, (x ∈ ⋃ i ∈ s, K i ↔ ∃ i ∈ s, p ∈ K i ∧ x ∈ K i) := by
  classical
  let bad := s.filter (fun i => p ∉ K i)
  let U := (⋃ i ∈ bad, K i)ᶜ
  have hU : IsOpen U := (isClosed_biUnion_finset
    (fun i hi => hK i (Finset.mem_filter.mp hi).1)).isOpen_compl
  have hp : p ∈ U := by
    intro hp
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp hp
    exact (Finset.mem_filter.mp hi).2 hpi
  refine ⟨U, hU, hp, ?_⟩
  intro x hx
  constructor
  · intro h
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
    have hpi : p ∈ K i := by
      by_contra hn
      exact hx (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩, hxi⟩)
    exact ⟨i, hi, hpi, hxi⟩
  · rintro ⟨i, hi, _, hxi⟩
    exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩

/-- Applied to raw finite plane edges, this constructs the local incident-edge
identity instead of assuming it as certificate data. -/
theorem finite_edges_localization {I : Type*} (s : Finset I)
    (a b : I → ℝ × ℝ) (p : ℝ × ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball p r,
      (x ∈ ⋃ i ∈ s, edgeSet (a i) (b i) ↔
        ∃ i ∈ s, p ∈ edgeSet (a i) (b i) ∧ x ∈ edgeSet (a i) (b i)) := by
  obtain ⟨U, hU, hp, hloc⟩ := finite_closed_localization s
    (fun i => edgeSet (a i) (b i)) (fun i _ => edgeSet_isClosed (a i) (b i)) p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  exact ⟨r, hr, fun x hx => hloc x (hball hx)⟩

/-- Every nonempty connected region avoiding the raw part boundaries has one
unique interior owner, derived from closedness, covering and interior disjointness. -/
theorem unique_interior_owner {X I : Type*} [TopologicalSpace X]
    (P : I → Set X) (hclosed : ∀ i, IsClosed (P i))
    (hdisjoint : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (S : Set X) (hnonempty : S.Nonempty) (hconn : IsPreconnected S)
    (hcover : S ⊆ ⋃ i, P i) (havoid : ∀ i, Disjoint S (frontier (P i))) :
    ∃! i, S ⊆ interior (P i) := by
  classical
  obtain ⟨x, hx⟩ := hnonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
  have inside : ∀ j, ∀ y ∈ S, y ∈ P j → y ∈ interior (P j) := by
    intro j y hy hyj
    by_contra hn
    have hf : y ∈ frontier (P j) := by
      rw [(hclosed j).frontier_eq]
      exact ⟨hyj, hn⟩
    exact Set.disjoint_left.mp (havoid j) hy hf
  have hpartition : S ⊆ interior (P i) ∪ (P i)ᶜ := by
    intro y hy
    by_cases h : y ∈ P i
    · exact Or.inl (inside i y hy h)
    · exact Or.inr h
  have hown : S ⊆ interior (P i) := by
    rcases hconn.subset_or_subset isOpen_interior (hclosed i).isOpen_compl
      (Set.disjoint_left.mpr (fun y hy hc => hc (interior_subset hy))) hpartition with hi | ho
    · exact hi
    · exact False.elim (ho hx hxi)
  refine ⟨i, hown, ?_⟩
  intro j hj
  by_contra hji
  exact Set.disjoint_left.mp (hdisjoint hji) (hj hx) (hown hx)

/-- The local ownership theorem uses only raw finite boundary edges. Boundary
avoidance in the neighborhood is reduced to the incident edges by construction. -/
theorem local_ownership_from_boundary_edges {I J : Type*}
    (P : I → Set (ℝ × ℝ)) (hclosed : ∀ i, IsClosed (P i))
    (hdisjoint : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (s : Finset J) (a b : J → ℝ × ℝ)
    (hboundary : ∀ i, frontier (P i) ⊆ ⋃ j ∈ s, edgeSet (a j) (b j))
    (p : ℝ × ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ S : Set (ℝ × ℝ), S.Nonempty → IsPreconnected S →
      S ⊆ Metric.ball p r → S ⊆ ⋃ i, P i →
      (∀ j ∈ s, p ∈ edgeSet (a j) (b j) → Disjoint S (edgeSet (a j) (b j))) →
      ∃! i, S ⊆ interior (P i) := by
  obtain ⟨r, hr, hloc⟩ := finite_edges_localization s a b p
  refine ⟨r, hr, ?_⟩
  intro S hS hconn hball hcover hlocal
  apply unique_interior_owner P hclosed hdisjoint S hS hconn hcover
  intro i
  apply Set.disjoint_left.mpr
  intro x hx hxf
  obtain ⟨j, hj, hpj, hxj⟩ := (hloc x (hball hx)).mp (hboundary i hxf)
  exact Set.disjoint_left.mp (hlocal j hj hpj) hx hxj

theorem left_endpoint_mem (a b : ℝ × ℝ) : a ∈ edgeSet a b := by
  refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
  simp [GeometricSubdivision.edgePoint]

/-- For an injective closed vertex list whose distinct edges intersect only at
shared endpoints, the incident edges at a vertex are precisely its two neighbors. -/
theorem vertex_incidence {I : Type*} (v : I → ℝ × ℝ)
    (hv : Function.Injective v) (next : Equiv.Perm I)
    (hsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i, v (next i)} : Set (ℝ × ℝ)) ∩ {v j, v (next j)})
    (k i : I) (hi : v k ∈ edgeSet (v i) (v (next i))) :
    i = k ∨ i = next.symm k := by
  by_cases h : k = i
  · exact Or.inl h.symm
  have hp := (hsimple k i h ⟨left_endpoint_mem (v k) (v (next k)), hi⟩).2
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with h | h
  · exact Or.inl (hv h).symm
  · right
    have hki : k = next i := hv h
    simpa using (congrArg next.symm hki).symm

/-- The open neighborhood and the two incident segments are obtained from the
raw simple-edge conditions, not supplied as a local certificate. -/
theorem local_boundary_at_vertex {I : Type*} [Fintype I]
    (v : I → ℝ × ℝ) (hv : Function.Injective v) (next : Equiv.Perm I)
    (hsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i, v (next i)} : Set (ℝ × ℝ)) ∩ {v j, v (next j)}) (k : I) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (v k) r,
      (x ∈ ⋃ i, edgeSet (v i) (v (next i)) ↔
        x ∈ edgeSet (v k) (v (next k)) ∪ edgeSet (v (next.symm k)) (v k)) := by
  classical
  obtain ⟨r,hr,hloc⟩ := finite_edges_localization Finset.univ v (fun i => v (next i)) (v k)
  refine ⟨r,hr,?_⟩
  intro x hx
  constructor
  · intro h
    have hu : x ∈ ⋃ i ∈ (Finset.univ : Finset I), edgeSet (v i) (v (next i)) := by
      simpa using h
    obtain ⟨i,_,hi,hxi⟩ := (hloc x hx).mp hu
    rcases vertex_incidence v hv next hsimple k i hi with rfl | rfl
    · exact Or.inl hxi
    · exact Or.inr (by simpa using hxi)
  · rintro (h | h)
    · exact mem_iUnion.mpr ⟨k,h⟩
    · exact mem_iUnion.mpr ⟨next.symm k, by simpa using h⟩

/-- Away from listed vertices, simplicity isolates a single raw boundary edge. -/
theorem local_boundary_off_vertices {I : Type*} [Fintype I]
    (v : I → ℝ × ℝ) (next : Equiv.Perm I)
    (hsimple : ∀ i j, i ≠ j →
      edgeSet (v i) (v (next i)) ∩ edgeSet (v j) (v (next j)) ⊆
        ({v i, v (next i)} : Set (ℝ × ℝ)) ∩ {v j, v (next j)})
    (p : ℝ × ℝ) (hp : p ∈ ⋃ i, edgeSet (v i) (v (next i)))
    (hvertex : ∀ i, p ≠ v i) :
    ∃ k, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball p r,
      (x ∈ ⋃ i, edgeSet (v i) (v (next i)) ↔ x ∈ edgeSet (v k) (v (next k))) := by
  classical
  obtain ⟨k,hpk⟩ := mem_iUnion.mp hp
  obtain ⟨r,hr,hloc⟩ := finite_edges_localization Finset.univ v (fun i => v (next i)) p
  refine ⟨k,r,hr,?_⟩
  intro x hx
  constructor
  · intro h
    have hu : x ∈ ⋃ i ∈ (Finset.univ : Finset I), edgeSet (v i) (v (next i)) := by
      simpa using h
    obtain ⟨i,_,hi,hxi⟩ := (hloc x hx).mp hu
    have hik : i = k := by
      by_contra hn
      have he := (hsimple i k hn ⟨hi,hpk⟩).1
      simp only [mem_insert_iff, mem_singleton_iff] at he
      exact he.elim (hvertex i) (hvertex (next i))
    simpa [hik] using hxi
  · intro h
    exact mem_iUnion.mpr ⟨k,h⟩

end PolygonDissection.LocalPolygonGeometry

#print axioms PolygonDissection.LocalPolygonGeometry.edgeSet_isCompact
#print axioms PolygonDissection.LocalPolygonGeometry.edgeSet_isClosed
#print axioms PolygonDissection.LocalPolygonGeometry.finite_closed_localization
#print axioms PolygonDissection.LocalPolygonGeometry.finite_edges_localization

#print axioms PolygonDissection.LocalPolygonGeometry.unique_interior_owner

#print axioms PolygonDissection.LocalPolygonGeometry.local_ownership_from_boundary_edges

#print axioms PolygonDissection.LocalPolygonGeometry.vertex_incidence
#print axioms PolygonDissection.LocalPolygonGeometry.local_boundary_at_vertex

#print axioms PolygonDissection.LocalPolygonGeometry.local_boundary_off_vertices
