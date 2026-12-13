import PolygonDissection.Research.Filling.Chambers
import PolygonDissection.Research.Filling.Domains

/-! # Filling the bounded complementary domains of a polygonal region -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

/-- Filling keeps the original set, has no bounded complementary
domains and exposes no new boundary points. -/
structure Envelope (A F : Set Plane) : Prop where
  compact : IsCompact F
  subset : A ⊆ F
  boundary : frontier F ⊆ A
  outside : IsConnected Fᶜ

theorem far_point (c : IsCompact H) : Hᶜ.Nonempty := by
  exact nonempty_compl.mpr c.ne_univ

/-- Take the complement of the component containing the exterior of H. -/
theorem exists_envelope (cl : IsClosed A) (c : IsCompact H) (ext : IsConnected Hᶜ)
    (sub : A ⊆ H) : ∃ F, Envelope A F ∧ F ⊆ H := by
  obtain ⟨x,hx⟩ := ext.nonempty
  let U := connectedComponentIn Aᶜ x
  have out : Hᶜ ⊆ U := ext.2.subset_connectedComponentIn hx (compl_subset_compl.mpr sub)
  have inH : Uᶜ ⊆ H := by simpa using compl_subset_compl.mpr out
  refine ⟨Uᶜ,⟨c.of_isClosed_subset cl.isOpen_compl.connectedComponentIn.isClosed_compl inH,?_,?_,?_⟩,inH⟩
  · exact fun _ a u => connectedComponentIn_subset Aᶜ x u a
  · rw [frontier_compl]
    apply (boundary_component cl.isOpen_compl _).trans
    rw [frontier_compl]
    exact cl.frontier_subset
  · rw [compl_compl]
    exact isConnected_connectedComponentIn_iff.mpr (fun h => hx (sub h))

namespace Envelope
variable (e : Envelope A F)
include e

theorem side (conn : IsPreconnected U) (avoid : Disjoint U A) :
    U ⊆ interior F ∨ U ⊆ Fᶜ :=
  RegularClosedFromSectors.side_dichotomy F U e.compact.isClosed conn
    (avoid.mono_right e.boundary)

theorem minimal (c : IsCompact H) (ext : IsConnected Hᶜ) (sub : A ⊆ H) : F ⊆ H := by
  rcases e.side ext.2 (disjoint_compl_left.mono_right sub) with inside | h
  · obtain ⟨x,hx⟩ := far_point (c.union e.compact)
    exact (hx (Or.inr (interior_subset (inside fun m => hx (.inl m))))).elim
  exact compl_subset_compl.mp h

theorem unique (d : Envelope A G) : F = G :=
  Subset.antisymm (e.minimal d.compact d.outside d.subset) (d.minimal e.compact e.outside e.subset)

theorem transport (f : Plane ≃ₜ Plane) : Envelope (f '' A) (f '' F) := by
  refine ⟨e.compact.image f.continuous,image_mono e.subset,?_,?_⟩
  · rw [← f.image_frontier]
    exact image_mono e.boundary
  rw [← f.image_compl]
  exact e.outside.image f f.continuous.continuousOn

theorem regular (reg : core A = A) : core F = F := by
  apply Subset.antisymm (core_subset e.compact.isClosed)
  intro z hz
  by_cases h : z ∈ interior F
  · exact subset_closure h
  exact closure_mono (interior_mono e.subset)
    (show z ∈ core A from reg.symm ▸ e.boundary ⟨subset_closure hz,h⟩)

theorem frontier_sub : frontier F ⊆ frontier A :=
  fun _ h => ⟨subset_closure (e.boundary h),fun k => h.2 (interior_mono e.subset k)⟩

/-- Filling creates no new supporting lines. -/
theorem polygonal (reg : core A = A) (b : SegmentCover (frontier A)) :
    PolygonalBoundary F :=
  (b.mono e.frontier_sub).polygonal (e.regular reg)

end Envelope

end
end PolygonDissection.Research.Filling
