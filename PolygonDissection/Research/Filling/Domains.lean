import PolygonDissection.Research.RowGraph.PolygonDomains

/-! # Both complementary domains of a simple polygonal boundary -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement RowGraph.Secant
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

export RowGraph.Secant (boundary_component domain)

theorem inside (s : SimplePolygon A) : IsConnected (interior A) :=
  domain s.1.isClosed s.2.2 s.2.1 s.1.ne_univ

theorem outside (s : SimplePolygon A) : IsConnected Aᶜ := by
  let V := (interior A)ᶜ
  have t : interior V = Aᶜ := by rw [show V = (interior A)ᶜ from rfl,
    interior_compl,simple_regular _ s]
  have q : frontier V = frontier A := by
    unfold V
    rw [frontier_compl,frontier,interior_interior,
      simple_regular _ s, s.1.isClosed.frontier_eq]
  have b : SimpleBoundary V := by rw [SimpleBoundary,q];exact s.2.2
  rw [← t]
  exact domain isOpen_interior.isClosed_compl b (t.symm ▸ nonempty_compl.mpr s.1.ne_univ)
    (by simpa [V] using s.2.1.ne_empty)

/-- A bounded closed region with interior whose boundary lies on a
simple polygonal boundary is the whole polygon. Neither convexity of
the host nor simplicity of the second boundary is needed. -/
theorem determined (s : SimplePolygon A) (c : IsCompact F)
    (ne : (interior F).Nonempty) (sub : frontier F ⊆ frontier A) : A = F := by
  have avoid : Disjoint Aᶜ (frontier F) :=
    disjoint_compl_left.mono_right (sub.trans s.1.isClosed.frontier_subset)
  have le : F ⊆ A := by
    rcases RegularClosedFromSectors.side_dichotomy F _ c.isClosed (outside s).2 avoid with e|e
    · obtain ⟨x,hx⟩ := nonempty_compl.mpr (s.1.union c).ne_univ
      exact (hx (Or.inr (interior_subset (e fun h => hx (.inl h))))).elim
    exact compl_subset_compl.mp e
  have ii : interior A ⊆ interior F := by
    apply (inside s).2.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨x,hx⟩ := ne
      exact ⟨x,interior_mono le hx,hx⟩
    rintro x ⟨l,r⟩
    by_contra miss
    exact (sub ⟨closure_mono interior_subset l,miss⟩).2 r
  refine Subset.antisymm ?_ le
  rw [← simple_regular _ s]
  exact closure_minimal (ii.trans interior_subset) c.isClosed

theorem interior_piece (s : SimplePolygon A) : InteriorConnectedPolygon A := by
  have c := inside s
  refine ⟨⟨s.1,simple_regular _ s ▸ c.closure,s.2.1,?_⟩,c⟩
  obtain ⟨n,_,v,_,eq,_⟩ := s.2.2
  exact ⟨n,v,fun i => v (ProblemStatement.next i),eq⟩

end
end PolygonDissection.Research.Filling
