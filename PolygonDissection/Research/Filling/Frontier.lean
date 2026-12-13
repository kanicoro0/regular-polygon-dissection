import PolygonDissection.Research.Filling.Envelope
import PolygonDissection.Research.Filling.Circuit

/-! # Only one interior component can approach a generic boundary point -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

theorem point_off_finite (op : IsOpen U) (z : U.Nonempty) (sub : U ⊆ F) (c : IsCompact F)
    (S : Finset Plane) : ∃ p ∈ frontier U, p ∉ S := by
  apply RowGraph.Secant.frontier_escapes op z _ S.countable_toSet
  intro e
  exact c.ne_univ (univ_subset_iff.mp (e ▸ closure_minimal sub c.isClosed))

/-- Away from its finite set of vertices, a segment graph lies
locally in one straight line. The covering segments may overlap. -/
theorem local_segment (D : SegmentGraph U) (hx : x ∈ U) (v : x ∉ D.verts) :
    ∃ a b : Plane, ∃ r > (0:ℝ), Metric.ball x r ∩ U ⊆ segment ℝ a b := by
  obtain ⟨a,b,_,h⟩ := local_line D hx v
  obtain ⟨r,hr,t⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨a,b,r,hr,fun _ m => t m.1 m.2⟩

/-- An exterior and two different interior components cannot all
approach the same point of a single boundary segment. -/
theorem one_side (D : SegmentGraph (frontier F)) (cl : IsClosed F)
    (fr : p ∈ frontier F) (v : p ∉ D.verts)
    (u : IsOpen U) (ui : U ⊆ interior F) (up : p ∈ closure U)
    (w : IsOpen V) (wi : V ⊆ interior F) (wp : p ∈ closure V) :
    ∃ C ⊆ interior F, IsPreconnected C ∧ (U ∩ C).Nonempty ∧ (V ∩ C).Nonempty := by
  obtain ⟨C,s,c,h⟩ := shared_patch D cl fr v (closure_mono ui up)
  exact ⟨C,s,c.isPreconnected,h U ui u up,h V wi w wp⟩

/-- It suffices for a connected subset of the interior to see the
entire frontier. Neither openness of the subset nor boundedness
of the closed region is required. -/
theorem connected_of_trace (cl : IsClosed F) (proper : F ≠ univ)
    (D : SegmentGraph (frontier F)) (conn : IsConnected U) (sub : U ⊆ interior F)
    (see : frontier F ⊆ closure U) : IsConnected (interior F) := by
  obtain ⟨x,hx⟩ := conn.1
  let C := connectedComponentIn (interior F)
  have sees := see.trans (closure_mono (conn.2.subset_connectedComponentIn hx sub))
  have op (y) : IsOpen (C y) := isOpen_interior.connectedComponentIn
  have s (y) : C y ⊆ interior F := connectedComponentIn_subset _ _
  suffices C x = interior F by
    exact this ▸ (isConnected_connectedComponentIn_iff.mpr (sub hx))
  apply Subset.antisymm (s x)
  intro y hy
  have proper' : closure (C y) ≠ univ := fun h =>
    proper (univ_subset_iff.mp (h ▸ closure_minimal ((s y).trans interior_subset) cl))
  obtain ⟨p,fr,off⟩ := RowGraph.Secant.frontier_escapes (op y)
    ⟨_,mem_connectedComponentIn hy⟩ proper' D.verts.countable_toSet
  have pf := frontier_interior_subset (boundary_component isOpen_interior y fr)
  obtain ⟨B,out,cb,⟨z,zu,zb⟩,w,wv,wb⟩ := one_side D cl pf off (op x) (s x)
    (sees pf) (op y) (s y) fr.1
  have eq := connectedComponentIn_eq zu
  rw [show C x = _ from eq]
  have b := cb.subset_connectedComponentIn zb out wb
  rw [connectedComponentIn_eq b,← connectedComponentIn_eq wv]
  exact mem_connectedComponentIn hy

theorem connected_interior (c : IsCompact F) (b : PolygonalBoundary F)
    (_op : IsOpen U) (conn : IsConnected U) (sub : U ⊆ interior F)
    (see : frontier F ⊆ closure U) : IsConnected (interior F) := by
  obtain ⟨n,a,d,eq⟩ := b
  obtain ⟨D⟩ : Nonempty (SegmentGraph (frontier F)) := eq.symm ▸ segment_graph a d
  exact connected_of_trace c.isClosed c.ne_univ D conn sub see

theorem Envelope.connected (e : Envelope A F) (reg : core A = A)
    (conn : IsConnected (interior A)) (poly : PolygonalBoundary F) :
    IsConnected (interior F) :=
  connected_interior e.compact poly isOpen_interior conn
    (interior_mono e.subset) (e.boundary.trans reg.symm.subset)

theorem Envelope.simple (e : Envelope A F) (reg : core A = A)
    (conn : IsConnected (interior A)) (b : SegmentCover (frontier A)) :
    SimplePolygon F := by
  obtain ⟨_,a,d,eq⟩ := e.polygonal reg b
  obtain ⟨D⟩ : Nonempty (SegmentGraph (frontier F)) := eq.symm ▸ segment_graph a d
  have inside := connected_of_trace e.compact.isClosed e.compact.ne_univ D conn
    (interior_mono e.subset) (e.boundary.trans reg.symm.subset)
  exact ⟨e.compact,inside.nonempty,circuit_boundary (e.regular reg) inside e.outside D⟩

end
end PolygonDissection.Research.Filling
