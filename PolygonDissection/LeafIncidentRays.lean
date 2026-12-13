import PolygonDissection.LeafTrueRunSegments
import PolygonDissection.LeafRayUniqueness

/-! The local boundary of the same owner has precisely the two
incident directed cells. This does not use the global vertex degree. -/
namespace PolygonDissection.LeafIncidentRays
open Set ProblemStatement LeafRigidCorners LeafTrueEdges LeafRawBridge
open GeometricSubdivision LocalPolygonGeometry CellOwnerWitness CellFaceOrder
open DirectedCells CellIncidence CellEdgeGraph LeafStraightRuns
noncomputable section

variable {I : Type*} [Fintype I] {n : I → ℕ}
  {v : ∀ i, Fin (n i) → Plane} {s : ∀ i, Fin (n i) → Finset ℝ}
  {Q : I → Set Plane}
variable (D : Data n v s Q) (V : Finset Plane)
variable (hex : ∀ i k t, t ∈ s i k ↔ 0 ≤ t ∧ t ≤ 1 ∧
  edgePoint (v i k) (v i (ProblemStatement.next k)) t ∈ V)

include hex in
theorem incident_same_owner (d e : Occurrence n s)
    (ho : e.1 = d.1) (hp : D.start d ∈ occurrenceSet v s e) :
    e = d ∨ e = D.phi.symm d := by
  have hm : D.start d ∈ occurrenceSet v s e ∩ (V : Set Plane) :=
    ⟨hp,(endpoint_membership D V hex d).1.2⟩
  rw [cell_endpoints D V hex e] at hm
  rcases mem_insert_iff.mp hm with h | h
  · exact Or.inl (raw_owner_start_injective D e d ho h.symm)
  · have he : D.phi e = d :=
      raw_owner_start_injective D (D.phi e) d ho
        ((D.phi_endpoint e).trans (mem_singleton_iff.mp h).symm)
    exact Or.inr (by rw [← he, Equiv.symm_apply_apply])

variable (hb : ∀ i, frontier (Q i) = ⋃ k, ProblemStatement.edge (v i) k)
variable (hvmem : ∀ i k, v i k ∈ V)

include hex hb hvmem in
theorem incident_neighborhood (d : Occurrence n s) :
    ∃ U : Set Plane, IsOpen U ∧ D.start d ∈ U ∧
      ∀ x ∈ U, x ∈ frontier (Q d.1) →
        x ∈ occurrenceSet v s d ∨ x ∈ occurrenceSet v s (D.phi.symm d) := by
  classical
  letI : Fintype (Occurrence n s) := Fintype.ofFinite _
  let S := Finset.univ.filter (fun e : Occurrence n s => e.1 = d.1)
  obtain ⟨U,hU,hp,hlocal⟩ := finite_closed_localization S
    (occurrenceSet v s) (fun e _ => by
      rw [occurrence_support D e]
      exact edgeSet_isClosed _ _) (D.start d)
  refine ⟨U,hU,hp,?_⟩
  intro x hx hfront
  obtain ⟨e,he,hmem⟩ := LocalRotationCover.boundary_cell_cover Q n v s V hb hex hvmem d.1 x hfront
  have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  obtain ⟨f,hf,hfp,hfx⟩ :=
    (hlocal x hx).mp (mem_iUnion₂.mpr ⟨e,heS,hmem⟩)
  rcases incident_same_owner D V hex d f (Finset.mem_filter.mp hf).2 hfp with h | h
  · exact Or.inl (h ▸ hfx)
  · exact Or.inr (h ▸ hfx)

include hex hb hvmem in
/-- A nonzero segment starting at a boundary vertex has one of the
two incident rays, even if its far endpoint is not a raw vertex. -/
theorem boundary_segment_ray (d : Occurrence n s) (b : Plane)
    (hne : b ≠ D.start d)
    (hseg : edgeSet (D.start d) b ⊆ frontier (Q d.1)) :
    ∃ c : Plane, (c = D.finish d ∨ c = D.start (D.phi.symm d)) ∧
      ∃ k : ℝ, 0 < k ∧
        b.1-(D.start d).1 = k*(c.1-(D.start d).1) ∧
        b.2-(D.start d).2 = k*(c.2-(D.start d).2) := by
  obtain ⟨U,hU,hp,hlocal⟩ := incident_neighborhood D V hex hb hvmem d
  let p := D.start d
  obtain ⟨t,ht,ht1,htU⟩ := short_ray p b U hU hp
  have hz : edgePoint p b t ∈ frontier (Q d.1) :=
    hseg ⟨t,⟨ht.le,ht1.le⟩,rfl⟩
  have hback : D.finish (D.phi.symm d) = p := by
    rw [← D.phi_endpoint (D.phi.symm d),Equiv.apply_symm_apply]
  have H (c : Plane) (hc : edgePoint p b t ∈ edgeSet p c) :
      ∃ k : ℝ, 0 < k ∧ b.1-p.1 = k*(c.1-p.1) ∧
        b.2-p.2 = k*(c.2-p.2) := by
    obtain ⟨u,hu,he⟩ := hc
    have hu0 : 0 < u := by
      by_contra hn
      have hzero : u = 0 := le_antisymm (le_of_not_gt hn) hu.1
      subst u
      have he' : edgePoint p b t = edgePoint p b 0 := by
        simpa [edgePoint] using he.symm
      exact (ne_of_gt ht) (edgePoint_injective p b hne.symm he')
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp [edgePoint] at hx hy
    refine ⟨u/t,div_pos hu0 ht,?_,?_⟩
    · field_simp [ne_of_gt ht]
      nlinarith only [hx]
    · field_simp [ne_of_gt ht]
      nlinarith only [hy]
  rcases hlocal _ htU hz with h | h
  · rw [occurrence_support D d] at h
    exact ⟨D.finish d,Or.inl rfl,H _ h⟩
  · rw [occurrence_support D (D.phi.symm d),hback,
      SimplePolygonLocal.edgeSet_eq_segment,segment_symm,
      ← SimplePolygonLocal.edgeSet_eq_segment] at h
    exact ⟨D.start (D.phi.symm d),Or.inr rfl,H _ h⟩

end
end PolygonDissection.LeafIncidentRays
