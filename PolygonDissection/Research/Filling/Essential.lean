import PolygonDissection.Research.Filling.Atomize

/-! # Counting interiors independently of null-set changes

A slit may split an interior without affecting a dissection up to
area zero. Taking the closure of the interior gives a canonical
representative with the smallest number of open components.
-/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope MeasureTheory Filter
open scoped Classical Topology
noncomputable section

variable {A B U V H G : Set Plane}

theorem SegmentCover.core_frontier (b : SegmentCover (frontier A)) :
    SegmentCover (frontier (core A)) :=
  b.mono (frontier_closure_subset.trans frontier_interior_subset)

theorem SegmentCover.ae_core (b : SegmentCover (frontier A)) : core A =ᵐ[volume] A := by
  have away : ∀ᵐ z ∂volume, z ∉ frontier A := by simpa [ae_iff] using b.null
  filter_upwards [away] with z hz
  apply propext
  refine ⟨fun h => ?_,fun h => subset_closure ((self_diff_frontier _).subset ⟨h,hz⟩)⟩
  exact interior_subset (Classical.byContradiction fun w => hz ⟨closure_mono interior_subset h,w⟩)

theorem regular_eq_of_ae (a : core A = A) (b : core B = B) (eq : A =ᵐ[volume] B) : A = B := by
  have sub {U V : Set Plane} (u : core U = U) (v : core V = V) (e : U =ᵐ[volume] V) :
      U ⊆ V := by
    have d : Dense {x | x ∈ U ↔ x ∈ V} :=
      Measure.dense_of_ae (μ := volume) (e.mono fun _ h => iff_of_eq h)
    have closed : IsClosed V := v ▸ (show IsClosed (core V) from isClosed_closure)
    apply u.symm.subset.trans
    apply closure_minimal _ closed
    apply (d.open_subset_closure_inter isOpen_interior).trans
    exact closure_minimal (fun _ h => h.2.mp (interior_subset h.1)) closed
  exact (sub a b eq).antisymm (sub b a eq.symm)

theorem SegmentCover.same_core (a : SegmentCover (frontier A)) (b : SegmentCover (frontier B)) :
    core A = core B ↔ A =ᵐ[volume] B := by
  have reg (U) : core (core U) = core U := regular_closure isOpen_interior
  exact ⟨fun h => a.ae_core.symm.trans (h.symm ▸ b.ae_core),fun h =>
    regular_eq_of_ae (reg _) (reg _) (a.ae_core.trans (h.trans b.ae_core.symm))⟩

theorem SegmentCover.core_le (a : SegmentCover (frontier A)) :
    Nat.card (ConnectedComponents (interior (core A))) ≤
      Nat.card (ConnectedComponents (interior A)) := by
  letI := components_finite (isOpen_interior (s := A)) (a.mono frontier_interior_subset)
  exact components_anti isOpen_interior (interior_maximal subset_closure isOpen_interior) interior_subset

/-- The least number of components among all polygonal
representatives equal almost everywhere, attained by the core. -/
theorem SegmentCover.minimal (a : SegmentCover (frontier A)) :
    IsLeast {m : ℕ | ∃ B, SegmentCover (frontier B) ∧ A =ᵐ[volume] B ∧
      Nat.card (ConnectedComponents (interior B)) = m}
      (Nat.card (ConnectedComponents (interior (core A)))) := by
  refine ⟨⟨core A,a.core_frontier,a.ae_core.symm,rfl⟩,?_⟩
  rintro _ ⟨B,b,h,rfl⟩
  rw [(a.same_core b).mpr h]
  exact b.core_le

theorem ae_motion (f : RigidMotion) (h : A =ᵐ[volume] B) :
    f.toEquiv '' A =ᵐ[volume] f.toEquiv '' B := by
  have keep (U : Set Plane) : volume (f.toEquiv '' U) = volume U := by
    simpa only [ProblemArea.area,ProblemArea.planeVolume_eq_volume] using
      ProblemArea.area_rigid_image f U
  rw [ae_eq_set,← image_diff f.toEquiv.injective,← image_diff f.toEquiv.injective,
    keep,keep,← ae_eq_set]
  exact h

theorem ae_cover {ι : Type*} [Countable ι] {P Q : ι → Set Plane}
    (h : ∀ i, P i =ᵐ[volume] Q i) : (⋃ i, P i) =ᵐ[volume] (⋃ i, Q i) := by
  have e : ∀ᵐ z ∂volume, ∀ i, z ∈ P i ↔ z ∈ Q i :=
    ae_all_iff.mpr (fun i => (h i).mono fun _ k => iff_of_eq k)
  filter_upwards [e] with z hz
  exact propext (mem_iUnion.trans ((exists_congr hz).trans mem_iUnion.symm))

/-- Normalize each label independently, then split into interiors.
This still uses the given rigid motion of each label. -/
theorem atomize_core {ι : Type*} [Fintype ι] {P : ι → Set Plane}
    (s : SimplePolygon H) (t : SimplePolygon G)
    (f : ι → RigidMotion) (b : ∀ i, SegmentCover (frontier (P i)))
    (c : (⋃ i, P i) =ᵐ[volume] H) (r : (⋃ i, (f i).toEquiv '' P i) =ᵐ[volume] G)
    (d : Pairwise (fun i j => AEDisjoint volume (P i) (P j)))
    (w : Pairwise (fun i j =>
      AEDisjoint volume ((f i).toEquiv '' P i) ((f j).toEquiv '' P j))) :
    CommonDissection InteriorConnectedPolygon H G
      (∑ i, Nat.card (ConnectedComponents (interior (core (P i))))) := by
  have l := fun i => (b i).ae_core
  have m := fun i => ae_motion (f i) (l i)
  exact atomize_ae s t f (fun i => (b i).core_frontier)
    ((ae_cover l).trans c) ((ae_cover m).trans r)
    (fun i j h => (d h).congr (l i) (l j))
    (fun i j h => (w h).congr (m i) (m j))

end
end PolygonDissection.Research.Filling
