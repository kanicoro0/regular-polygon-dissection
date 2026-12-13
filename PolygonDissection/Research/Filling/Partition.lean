import PolygonDissection.Research.Filling.Frontier
import PolygonDissection.InteriorScopeNormalization
import PolygonDissection.ProblemArea

/-! # Partitions by regular closed cores -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

/-- The data recovered on one shore after removing zero-width appendages. -/
structure Partition {n : ℕ} (H : Set Plane) (P : Fin n → Set Plane) : Prop where
  compact : IsCompact H
  exterior : IsConnected Hᶜ
  regular : core H = H
  piece : ∀ i, IsCompact (P i)
  reg : ∀ i, core (P i) = P i
  conn : ∀ i, IsConnected (interior (P i))
  poly : ∀ i, PolygonalBoundary (P i)
  cover : (⋃ i, P i) = H
  dis : Pairwise (fun i j => Disjoint (interior (P i)) (P j))

variable {n : ℕ} {P Q : Fin n → Set Plane} {i j k : Fin n}

theorem core_partition (s : SimplePolygon H)
    (p : ∀ i, InteriorConnectedPolygon (P i)) (c : (⋃ i, P i) = H)
    (d : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    Partition H (fun i => core (P i)) := by
  have r : core H = H := RowGraph.Secant.simple_regular H s
  have cl (i) := (p i).1.1.isClosed
  exact ⟨s.1,outside s,r,
    fun i => (p i).1.1.of_isClosed_subset isClosed_closure (core_subset (cl i)),
    fun i => congrArg closure (core_interior (cl i)),
    fun i => by rw [core_interior (cl i)];exact (p i).2,
    fun i => (of_boundary (p i).1.2.2.2).polygonal_core,
    core_cover P cl r c,fun i j h => by
      change Disjoint (interior (core (P i))) (core (P j))
      rw [core_interior (cl i)]
      exact (d h).closure_right isOpen_interior⟩

theorem both_partitions (s : SimplePolygon H) (t : SimplePolygon G)
    (d : CommonDissection InteriorConnectedPolygon H G n) :
    ∃ (P : Fin n → Set Plane) (f : Fin n → RigidMotion),
    Partition H P ∧ Partition G (fun i => (f i).toEquiv '' P i) := by
  obtain ⟨A,f,p,c,l,d,b⟩ := d
  refine ⟨_,f,core_partition s p c d,?_⟩
  simp_rw [image_core]
  exact core_partition t (fun i => image_interiorConnectedPolygon (p i)
    (f i).toEquiv one_ne_zero fun x y => by simpa using (f i).preserves x y) l b

open MeasureTheory ProblemArea

theorem SegmentCover.null (poly : SegmentCover A) : volume A = 0 := by
  obtain ⟨n,a,b,eq⟩ := poly
  apply measure_mono_null eq
  apply measure_iUnion_null
  intro i
  obtain ⟨l,onto,line⟩ := line_coord (a i) (b i)
  refine measure_mono_null ?_ ((convex_segment (a i) (b i) : Convex ℝ _).addHaar_frontier volume)
  intro z hz
  refine ⟨subset_closure hz,fun h => ?_⟩
  have dense : Dense (l ⁻¹' ({l (a i)} : Set ℝ)ᶜ) :=
    (dense_compl_singleton _).preimage (l.isOpenMap onto)
  obtain ⟨x,hx,u⟩ := dense.inter_open_nonempty _ isOpen_interior ⟨z,h⟩
  exact u (line _ (interior_subset hx))

/-- The measure identity needs no restrictions on the incidence graph,
interior connectivity or shared boundaries. -/
theorem area_partition (poly : ∀ i, PolygonalBoundary (P i)) (c : (⋃ i, P i) = H)
    (d : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    area H = ∑' i, area (P i) := by
  unfold area
  rw [planeVolume_eq_volume,← c]
  refine le_antisymm (measure_iUnion_le _) ?_
  calc
    _ = ∑' i, volume (interior (P i)) := tsum_congr fun i =>
      (measure_interior_of_null_frontier (of_boundary (poly i)).null).symm
    _ = volume (⋃ i, interior (P i)) := (measure_iUnion d
      (fun _ => isOpen_interior.measurableSet)).symm
    _ ≤ _ := measure_mono (iUnion_mono fun _ => interior_subset)

theorem closed_full_area (c : IsCompact F) (reg : core H = H)
    (sub : F ⊆ H) (eq : area F = area H) : F = H := by
  apply Subset.antisymm sub
  suffices h : interior H ⊆ F by
    exact reg.symm.subset.trans (closure_minimal h c.isClosed)
  intro z hz
  by_contra h
  have pos := (isOpen_interior.inter c.isClosed.isOpen_compl).measure_pos volume
    (show (interior H ∩ Fᶜ).Nonempty from ⟨z,hz,h⟩)
  unfold area at eq
  rw [planeVolume_eq_volume] at eq
  have zero : volume (H \ F) = 0 := by
    rw [measure_diff sub c.measurableSet.nullMeasurableSet c.measure_lt_top.ne,eq,tsub_self]
  exact pos.ne' (measure_mono_null (inter_subset_inter_left Fᶜ interior_subset) zero)

namespace Partition

variable (d : Partition H P)
include d

theorem sub (i : Fin n) : P i ⊆ H := d.cover ▸ subset_iUnion P i

theorem fills (i : Fin n) : ∃ F, Envelope (P i) F :=
  (exists_envelope (d.piece i).isClosed d.compact d.exterior (d.sub i)).imp
    fun _ h => h.1

theorem simple (e : Envelope (P i) F) : SimplePolygon F :=
  e.simple (d.reg i) (d.conn i) (of_boundary (d.poly i))

theorem total : area H = ∑' i, area (P i) :=
  area_partition d.poly d.cover (fun _ _ h => (d.dis h).mono_right interior_subset)

theorem equal_area {f : Fin n → RigidMotion} (b : Partition G (fun i => (f i).toEquiv '' P i)) :
    area H = area G := by
  rw [d.total,b.total]
  exact tsum_congr fun i => (area_rigid_image (f i) (P i)).symm

theorem contained (e : Envelope (P i) F) : F ⊆ H :=
  e.minimal d.compact d.exterior (d.sub i)

theorem full_iff (e : Envelope (P i) F) : F = H ↔ area F = area H :=
  ⟨fun h => congrArg _ h,closed_full_area e.compact d.regular (d.contained e)⟩

end Partition

end
end PolygonDissection.Research.Filling
