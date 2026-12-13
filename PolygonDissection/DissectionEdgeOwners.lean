import PolygonDissection.CommonStraightChart
import PolygonDissection.ExactEdgeSubdivision

open Set
namespace PolygonDissection.DissectionEdgeOwners
open LocalPolygonGeometry AffineSectorTransport CommonEdgeOwners CommonStraightChart
noncomputable section

/-- The original simple target and parts supply boundary lists for all labels,
including the exterior. Every nonvertex point on a part boundary has two owners. -/
theorem dissection_boundary_two_owners {I : Type*} [Fintype I]
    (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X) (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i)=X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option I → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
      (∀ i, 3 ≤ n i ∧ Function.Injective (v i) ∧
        frontier (withExterior X P i) = ⋃ k, ProblemStatement.edge (v i) k) ∧
      ∀ p : Plane, (∀ i k, p ≠ v i k) → ∀ a : I, p ∈ frontier (P a) →
        ∃ i j : Option I, i ≠ j ∧ ∀ k, p ∈ withExterior X P k ↔ k=i ∨ k=j := by
  classical
  let Q := withExterior X P
  have hext := exterior_data X hX.1.isClosed (SimplePolygonLocal.simple_polygon_regular_closed X hX)
  have hbnd (i : Option I) : ProblemStatement.SimpleBoundary (Q i) := by
    cases i with
    | none =>
      obtain ⟨n,hn,v,hv,hb,hs⟩ := hX.2.2
      exact ⟨n,hn,v,hv,hext.2.2.trans hb,hs⟩
    | some i => exact (hP i).2.2
  choose n hn v hv hb hs using hbnd
  obtain ⟨hc,hreg,hall,hpair⟩ := withExterior_data X P hX hP hcover hdis
  refine ⟨n,v,fun i => ⟨hn i,hv i,hb i⟩,?_⟩
  intro p hnov a hpa
  exact raw_boundaries_exactly_two Q hc hreg hpair hall n hn v hv hb hs p hnov
    (some a) (hP a) hpa

/-- The midpoint of any exact cell on a raw edge avoids all specified raw
vertices. This is a direct consequence of the already constructed exact cells. -/
theorem cell_midpoint_not_vertex (V : Finset Plane) (a b : Plane)
    (s : Finset ℝ)
    (hs : ∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint a b t ∈ V)
    (u w : ℝ) (hu : u ∈ s) (hw : w ∈ s) (huw : u < w)
    (hgap : ∀ t ∈ s, ¬ (u < t ∧ t < w)) :
    GeometricSubdivision.edgePoint a b ((u+w)/2) ∉ V := by
  intro hmid
  have hu0 := ((hs u).mp hu).1
  have hw1 := ((hs w).mp hw).2.1
  have hm0 : 0 ≤ (u+w)/2 := by linarith
  have hm1 : (u+w)/2 ≤ 1 := by linarith
  exact hgap ((u+w)/2) ((hs _).mpr ⟨hm0,hm1,hmid⟩) ⟨by linarith,by linarith⟩

/-- Avoidance of the finite raw vertex union is exactly the nonvertex condition
required by the two-owner theorem. -/
theorem raw_vertex_union_avoidance {I : Type*} [Fintype I]
    (n : I → ℕ) (v : ∀ i, Fin (n i) → Plane) (p : Plane)
    (hp : p ∉ (Finset.univ.biUnion (fun i => Finset.univ.image (v i)))) :
    ∀ i k, p ≠ v i k := by
  classical
  intro i k he
  apply hp
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ i,?_⟩
  exact Finset.mem_image.mpr ⟨k,Finset.mem_univ k,he.symm⟩

/-- Raw edge cells, their closed-interval coverage, and their two owners are
constructed from the original target/part definitions in one theorem. -/
theorem raw_edge_cells_two_owners {I : Type*} [Fintype I]
    (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X) (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i)=X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ n : Option I → ℕ, ∃ v : ∀ i, Fin (n i) → Plane,
      ∀ a : I, ∀ k : Fin (n (some a)), ∃ s : Finset ℝ,
        let V := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
        let A := v (some a) k
        let B := v (some a) (ProblemStatement.next k)
        (∀ t, t ∈ s ↔ 0 ≤ t ∧ t ≤ 1 ∧ GeometricSubdivision.edgePoint A B t ∈ V) ∧
        (∀ t, 0 ≤ t → t ≤ 1 → ∃ u ∈ s, ∃ w ∈ s, u ≤ t ∧ t ≤ w ∧ u < w ∧
          ∀ z ∈ s, ¬ (u < z ∧ z < w)) ∧
        ∀ u ∈ s, ∀ w ∈ s, u < w → (∀ z ∈ s, ¬ (u < z ∧ z < w)) →
          ∃ i j : Option I, i ≠ j ∧ ∀ l,
            GeometricSubdivision.edgePoint A B ((u+w)/2) ∈ withExterior X P l ↔ l=i ∨ l=j := by
  classical
  obtain ⟨n,v,hbound,howners⟩ := dissection_boundary_two_owners X P hX hP hcover hdis
  let V : Finset Plane := Finset.univ.biUnion (fun i => Finset.univ.image (v i))
  have hvmem (i : Option I) (k : Fin (n i)) : v i k ∈ V := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ i,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩
  refine ⟨n,v,?_⟩
  intro a k
  let A := v (some a) k
  let B := v (some a) (ProblemStatement.next k)
  have hab : A ≠ B := by
    intro he
    have hk := (hbound (some a)).2.1 he
    exact SimplePolygonLocal.next_ne_self (hbound (some a)).1 k hk.symm
  obtain ⟨s,hs,hcells⟩ := ExactEdgeSubdivision.plane_subdivision V A B hab
    (hvmem (some a) k) (hvmem (some a) (ProblemStatement.next k))
  refine ⟨s,hs,hcells,?_⟩
  intro u hu w hw huw hgap
  let p := GeometricSubdivision.edgePoint A B ((u+w)/2)
  have hpnov : ∀ i l, p ≠ v i l := raw_vertex_union_avoidance n v p
    (cell_midpoint_not_vertex V A B s hs u w hu hw huw hgap)
  have hpedge : p ∈ edgeSet A B := by
    have hu0 := ((hs u).mp hu).1
    have hw1 := ((hs w).mp hw).2.1
    exact ⟨(u+w)/2,⟨by linarith,by linarith⟩,rfl⟩
  have hpboundary : p ∈ frontier (P a) := by
    have he : p ∈ ProblemStatement.edge (v (some a)) k := by
      simpa only [ProblemStatement.edge,← SimplePolygonLocal.edgeSet_eq_segment] using hpedge
    have hfull := (hbound (some a)).2.2
    change frontier (P a) = _ at hfull
    rw [hfull]
    exact mem_iUnion.mpr ⟨k,he⟩
  exact howners p hpnov a hpboundary

end
end PolygonDissection.DissectionEdgeOwners

#print axioms PolygonDissection.DissectionEdgeOwners.dissection_boundary_two_owners

#print axioms PolygonDissection.DissectionEdgeOwners.cell_midpoint_not_vertex

#print axioms PolygonDissection.DissectionEdgeOwners.raw_vertex_union_avoidance

#print axioms PolygonDissection.DissectionEdgeOwners.raw_edge_cells_two_owners
