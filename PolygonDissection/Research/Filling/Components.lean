import PolygonDissection.Research.Filling.Chambers
import PolygonDissection.Research.Filling.Domains

/-! # Interior components of sets with a finite segment cover -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

/-- The component as a subset of the original plane. -/
def region (c : ConnectedComponents U) : Set Plane :=
  Subtype.val '' ((ConnectedComponents.mk : U → ConnectedComponents U) ⁻¹' {c})

theorem region_mk (z : U) :
    region (ConnectedComponents.mk z) = connectedComponentIn U z.val := by
  rw [region,connectedComponents_preimage_singleton,connectedComponentIn_eq_image z.property]

theorem region_sub (c : ConnectedComponents U) : region c ⊆ U := by
  rintro _ ⟨z,_,rfl⟩
  exact z.property

theorem region_open (op : IsOpen U) (c : ConnectedComponents U) : IsOpen (region c) := by
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [region_mk]
  exact op.connectedComponentIn

theorem region_frontier (op : IsOpen U) (c : ConnectedComponents U) :
    frontier (region c) ⊆ frontier U := by
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [region_mk]
  exact boundary_component op _

theorem region_conn (c : ConnectedComponents U) : IsConnected (region c) := by
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [region_mk]
  exact isConnected_connectedComponentIn_iff.mpr z.property

theorem component_disjoint {c d : ConnectedComponents U} (ne : c ≠ d) :
    Disjoint (region c) (region d) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,(h : ConnectedComponents.mk z = c),rfl⟩
    ⟨y,(k : ConnectedComponents.mk y = d),e⟩
  exact ne (h.symm.trans ((congrArg ConnectedComponents.mk (Subtype.ext e.symm)).trans k))

theorem region_cover (m : x ∈ U) : ∃ c : ConnectedComponents U, x ∈ region c :=
  ⟨ConnectedComponents.mk ⟨x,m⟩,⟨x,m⟩,rfl,rfl⟩

theorem iUnion_region : (⋃ c : ConnectedComponents U, region c) = U :=
  Subset.antisymm (iUnion_subset region_sub) fun _ h => mem_iUnion.mpr (region_cover h)

/-- Each open component contains an entire nonempty member of
any relatively dense family of preconnected subsets. -/
theorem components_embed {ι : Type*} (op : IsOpen U) (S : ι → Set Plane)
    (inside : ∀ i, IsPreconnected (S i) ∧ S i ⊆ U) (dense : U ⊆ closure (⋃ i, S i)) :
    ∃ f : ConnectedComponents U → ι, Function.Injective f ∧
      ∀ c, (S (f c)).Nonempty ∧ S (f c) ⊆ region c := by
  have each (c : ConnectedComponents U) : ∃ i, (S i).Nonempty ∧ S i ⊆ region c := by
    obtain ⟨x,hx⟩ := (region_conn c).nonempty
    obtain ⟨y,r,u⟩ := mem_closure_iff.mp (dense (region_sub c hx)) _ (region_open op c) hx
    obtain ⟨i,h⟩ := mem_iUnion.mp u
    refine ⟨i,⟨y,h⟩,?_⟩
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
    rw [region_mk] at r ⊢
    rw [connectedComponentIn_eq r]
    exact (inside i).1.subset_connectedComponentIn h (inside i).2
  choose f hf using each
  refine ⟨f,?_,hf⟩
  intro i j e
  obtain ⟨x,hx⟩ := (hf i).1
  exact Classical.byContradiction fun h =>
    Set.disjoint_left.mp (component_disjoint h) ((hf i).2 hx) ((hf j).2 (e ▸ hx))

/-- The line arrangement supplies a finite such family. -/
theorem components_finite (op : IsOpen U) (b : SegmentCover (frontier U)) :
    Finite (ConnectedComponents U) := by
  obtain ⟨C,fin,cv,cov⟩ := chambers op b
  letI := fin.fintype
  rw [← closure_iUnion_of_finite] at cov
  obtain ⟨f,h,_⟩ := components_embed op (fun z : C => z.val)
    (fun z => ⟨(cv _ z.property).1.isPreconnected,(cv _ z.property).2⟩)
    (subset_closure.trans cov.subset)
  exact Finite.of_injective f h

/-- In particular the number of components cannot increase on
passing from a subspace to an open region in which it is dense. -/
theorem components_anti [Finite (ConnectedComponents U)] (op : IsOpen V)
    (sub : U ⊆ V) (dense : V ⊆ closure U) :
    Nat.card (ConnectedComponents V) ≤ Nat.card (ConnectedComponents U) := by
  obtain ⟨f,h,_⟩ := components_embed op (region (U := U))
    (fun u => ⟨(region_conn u).2,(region_sub u).trans sub⟩)
    (by rw [iUnion_region];exact dense)
  exact Nat.card_le_card_of_injective f h

theorem closure_piece (op : IsOpen U) (conn : IsConnected U)
    (b : SegmentCover (frontier U)) (c : IsCompact H) (sub : U ⊆ H) :
    InteriorConnectedPolygon (closure U) := by
  have inc : U ⊆ interior (closure U) := interior_maximal subset_closure op
  exact ⟨⟨c.of_isClosed_subset isClosed_closure (closure_minimal sub c.isClosed),
    conn.closure,conn.nonempty.mono inc,b.polygonal_closure op⟩,
    conn.subset_closure inc interior_subset⟩

theorem close_disjoint (v : IsOpen V) (d : Disjoint U V) :
    Disjoint (interior (closure U)) (interior (closure V)) :=
  (((d.closure_left v).mono_left interior_subset).closure_right isOpen_interior).mono_right
    interior_subset

variable {ι : Type*} {P : ι → Set Plane}

/-- The actual index type of the decomposition into connected
interiors. Empty interiors contribute no indices. -/
abbrev Atoms (P : ι → Set Plane) := (i : ι) × ConnectedComponents (interior (P i))

theorem atoms_finite [Finite ι] (b : ∀ i, SegmentCover (frontier (P i))) :
    Finite (Atoms P) := by
  letI (i) := components_finite (isOpen_interior (s := P i)) ((b i).mono frontier_interior_subset)
  unfold Atoms
  infer_instance

theorem atom_disjoint (d : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    {i j : Atoms P} (ne : i ≠ j) : Disjoint (region i.2) (region j.2) := by
  obtain ⟨a,c⟩ := i
  obtain ⟨b,t⟩ := j
  by_cases m : a = b
  · subst b
    exact component_disjoint (show c ≠ t from fun e => ne (by rw [e]))
  exact (d m).mono (region_sub c) (region_sub t)

end
end PolygonDissection.Research.Filling
