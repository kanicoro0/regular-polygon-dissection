import PolygonDissection.Research.Filling.Components
import PolygonDissection.Research.Filling.Partition

/-! # Dissecting by closures of interior components -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

open MeasureTheory

theorem SegmentCover.dense (b : SegmentCover A) : Dense Aᶜ := by
  have z : interior A = ∅ := not_nonempty_iff_eq_empty.mp fun h =>
    (isOpen_interior.measure_pos volume h).ne' (measure_mono_null interior_subset b.null)
  rw [dense_iff_closure_eq,closure_compl,z,compl_empty]

variable {ι : Type*} {P : ι → Set Plane}

/-- Both covers use the very same components, indexed before moving
any pieces. Agreement on a dense set suffices, even if the
placement is by arbitrary ambient homeomorphisms. -/
theorem atom_cover_dense [Finite ι] (s : SimplePolygon H) (f : ι → Plane ≃ₜ Plane)
    (b : ∀ i, SegmentCover (frontier (P i))) (c : Dense {x | x ∈ (⋃ i, f i '' P i) ↔ x ∈ H}) :
    (⋃ a : Atoms P, f a.1 '' closure (region a.2)) = H := by
  letI := atoms_finite b
  simp_rw [Homeomorph.image_closure]
  rw [← closure_iUnion_of_finite]
  have dense : Dense (⋂ i, (frontier (f i '' P i))ᶜ) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro i
    rw [← (f i).image_frontier,← (f i).image_compl,dense_iff_closure_eq,
      ← (f i).image_closure,(b i).dense.closure_eq]
    rw [image_univ,(f i).surjective.range_eq]
  apply Subset.antisymm
  · apply closure_minimal _ s.1.isClosed
    apply iUnion_subset
    intro a
    apply (c.open_subset_closure_inter ((f a.1).isOpenMap _ (region_open isOpen_interior a.2))).trans
    apply closure_minimal _ s.1.isClosed
    rintro _ ⟨⟨y,hy,rfl⟩,u⟩
    exact u.mp (mem_iUnion.mpr ⟨a.1,y,interior_subset (region_sub _ hy),rfl⟩)
  refine (RowGraph.Secant.simple_regular _ s).symm.subset.trans ?_
  apply closure_minimal _ isClosed_closure
  have both := dense.inter_of_isOpen_left c
    (isOpen_iInter_of_finite fun _ => isClosed_frontier.isOpen_compl)
  apply (both.open_subset_closure_inter isOpen_interior).trans
  apply closure_mono
  rintro x ⟨m,away,u⟩
  obtain ⟨i,hx⟩ := mem_iUnion.mp (u.mpr (interior_subset m))
  have u : x ∈ interior (f i '' P i) :=
    (self_diff_frontier _).subset ⟨hx,mem_iInter.mp away i⟩
  rw [← (f i).image_interior] at u
  obtain ⟨y,hy,rfl⟩ := u
  obtain ⟨a,h⟩ := region_cover hy
  exact mem_iUnion.mpr ⟨⟨i,a⟩,y,h,rfl⟩

/-- Both covers use the very same components, indexed before moving
any pieces. Ambient homeomorphisms suffice here. -/
theorem atom_cover [Finite ι] (s : SimplePolygon H) (f : ι → Plane ≃ₜ Plane)
    (b : ∀ i, SegmentCover (frontier (P i))) (c : (⋃ i, f i '' P i) = H) :
    (⋃ a : Atoms P, f a.1 '' closure (region a.2)) = H :=
  atom_cover_dense s f b (by simp [c])

theorem atom_separation (f : ι → Plane ≃ₜ Plane)
    (d : Pairwise (fun i j => Disjoint (interior (f i '' P i)) (interior (f j '' P j))))
    {a b : Atoms P} (ne : a ≠ b) :
    Disjoint (interior (f a.1 '' closure (region a.2)))
      (interior (f b.1 '' closure (region b.2))) := by
  rw [Homeomorph.image_closure,Homeomorph.image_closure]
  apply close_disjoint ((f b.1).isOpenMap _ (region_open isOpen_interior b.2))
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  by_cases m : i = j
  · subst j
    have h : x ≠ y := fun e => ne (by rw [e])
    exact disjoint_image_of_injective (f i).injective (component_disjoint h)
  have sub (i) (x : ConnectedComponents (interior (P i))) :
      f i '' region x ⊆ interior (f i '' P i) := by
    rw [← Homeomorph.image_interior]
    exact image_mono (region_sub _)
  exact (d m).mono (sub i x) (sub j y)

/-- The count is the number of components before taking closures.
The original motions act on all components of the same piece. -/
theorem atomize_dense [Fintype ι] (s : SimplePolygon H) (t : SimplePolygon G)
    (f : ι → RigidMotion) (b : ∀ i, SegmentCover (frontier (P i)))
    (c : Dense {x | x ∈ ⋃ i, P i ↔ x ∈ H})
    (r : Dense {x | x ∈ ⋃ i, (f i).toEquiv '' P i ↔ x ∈ G})
    (d : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (w : Pairwise (fun i j =>
      Disjoint (interior ((f i).toEquiv '' P i)) (interior ((f j).toEquiv '' P j)))) :
    CommonDissection InteriorConnectedPolygon H G
      (∑ i, Nat.card (ConnectedComponents (interior (P i)))) := by
  letI (i) := components_finite (isOpen_interior (s := P i)) ((b i).mono frontier_interior_subset)
  rw [← Nat.card_sigma]
  let e := (Finite.equivFin (Atoms P)).symm
  let body (a : Atoms P) := closure (region a.2)
  let u (i) := motionHomeo (f i)
  have left : (⋃ a, body a) = H := by
    have eq : Dense {x | x ∈ ⋃ i, Homeomorph.refl Plane '' P i ↔ x ∈ H} := by simpa using c
    simpa [body] using atom_cover_dense s (fun _ => Homeomorph.refl Plane) b eq
  have right : (⋃ a : Atoms P, (f a.1).toEquiv '' body a) = G := atom_cover_dense t u b r
  refine ⟨body ∘ e,fun i => f (e i).1,?_,(e.surjective.iUnion_comp body).trans left,
    (e.surjective.iUnion_comp (fun a => (f a.1).toEquiv '' body a)).trans right,?_,?_⟩
  · intro i
    exact closure_piece (region_open isOpen_interior _) (region_conn _)
      ((b (e i).1).mono ((region_frontier isOpen_interior _).trans frontier_interior_subset))
      s.1 (subset_closure.trans ((subset_iUnion body (e i)).trans left.subset))
  · exact fun _ _ n => close_disjoint (region_open isOpen_interior _)
      (atom_disjoint d (e.injective.ne n))
  exact fun _ _ n => atom_separation u w (e.injective.ne n)

theorem atomize [Fintype ι] (s : SimplePolygon H) (t : SimplePolygon G)
    (f : ι → RigidMotion) (b : ∀ i, SegmentCover (frontier (P i)))
    (c : (⋃ i, P i) = H) (r : (⋃ i, (f i).toEquiv '' P i) = G)
    (d : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (w : Pairwise (fun i j =>
      Disjoint (interior ((f i).toEquiv '' P i)) (interior ((f j).toEquiv '' P j)))) :
    CommonDissection InteriorConnectedPolygon H G
      (∑ i, Nat.card (ConnectedComponents (interior (P i)))) :=
  atomize_dense s t f b (by simp [c]) (by simp [r]) d w

/-- Positive area is required in every nonempty open set. This
allows both omissions and overlaps of measure zero. -/
theorem atomize_ae [Fintype ι] (s : SimplePolygon H) (t : SimplePolygon G)
    (f : ι → RigidMotion) (b : ∀ i, SegmentCover (frontier (P i)))
    (c : (⋃ i, P i) =ᵐ[volume] H) (r : (⋃ i, (f i).toEquiv '' P i) =ᵐ[volume] G)
    (d : Pairwise (fun i j => AEDisjoint volume (P i) (P j)))
    (w : Pairwise (fun i j =>
      AEDisjoint volume ((f i).toEquiv '' P i) ((f j).toEquiv '' P j))) :
    CommonDissection InteriorConnectedPolygon H G
      (∑ i, Nat.card (ConnectedComponents (interior (P i)))) := by
  have dense {U V : Set Plane} (e : U =ᵐ[volume] V) : Dense {x | x ∈ U ↔ x ∈ V} :=
    Measure.dense_of_ae (μ := volume) (e.mono fun _ h => iff_of_eq h)
  have open_dis {U V : Set Plane} (e : AEDisjoint volume U V) :
      Disjoint (interior U) (interior V) :=
    disjoint_iff_inter_eq_empty.mpr ((isOpen_interior.inter isOpen_interior).measure_zero_iff_eq_empty
      (μ := volume) |>.mp (e.mono interior_subset interior_subset))
  exact atomize_dense s t f b (dense c) (dense r) (fun _ _ h => open_dis (d h))
    (fun _ _ h => open_dis (w h))

theorem component_le_one (h : IsPreconnected U) :
    Nat.card (ConnectedComponents U) ≤ 1 := by
  have t := preconnectedSpace_iff_connectedComponent.mp
    (isPreconnected_iff_preconnectedSpace.mp h)
  have inj : Function.Injective (fun _ : ConnectedComponents U => ()) := by
    intro i j _
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe j
    exact ConnectedComponents.coe_eq_coe.mpr ((t x).trans (t y).symm)
  simpa using Nat.card_le_card_of_injective _ inj

/-- Open, closed or mixed edge conventions are allowed. Pieces of
empty interior may be discarded. -/
theorem reduce_components {n : ℕ} (s : SimplePolygon H) (t : SimplePolygon G)
    (d : CommonDissection (fun A => SegmentCover (frontier A) ∧
      IsPreconnected (interior A)) H G n) :
    ∃ k ≤ n, CommonDissection InteriorConnectedPolygon H G k := by
  obtain ⟨P,f,b,c,r,d,w⟩ := d
  refine ⟨_,?_,atomize s t f (fun i => (b i).1) c r d w⟩
  simpa using Finset.sum_le_card_nsmul Finset.univ
    (fun i => Nat.card (ConnectedComponents (interior (P i)))) 1
    (fun i _ => component_le_one (b i).2)

end
end PolygonDissection.Research.Filling
