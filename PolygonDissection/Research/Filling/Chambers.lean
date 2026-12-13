import PolygonDissection.InteriorScopeArrangement

/-! # From a finite cover of a boundary to actual segments -/
namespace PolygonDissection.Research.Filling
open Set ProblemStatement InteriorScope
open scoped Classical Topology
noncomputable section

variable {A F H G U V : Set Plane} {x y p : Plane}

/-- A finite segment cover permits gaps, missing points and isolated
points. There is no closedness condition on the set being covered. -/
def SegmentCover (S : Set Plane) : Prop :=
  ∃ n : ℕ, ∃ a b : Fin n → Plane, S ⊆ ⋃ i, segment ℝ (a i) (b i)

theorem SegmentCover.mono (b : SegmentCover A) (sub : F ⊆ A) : SegmentCover F := by
  obtain ⟨n,a,b,h⟩ := b
  exact ⟨n,a,b,sub.trans h⟩

theorem of_boundary (b : PolygonalBoundary A) : SegmentCover (frontier A) := by
  obtain ⟨n,a,b,h⟩ := b
  exact ⟨n,a,b,h.subset⟩

theorem line_coord (a b : Plane) :
    ∃ l : Plane →L[ℝ] ℝ, Function.Surjective l ∧ ∀ z ∈ segment ℝ a b, l z = l a := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  obtain ⟨l,s,e⟩ : ∃ l : Plane →L[ℝ] ℝ, Function.Surjective l ∧ l a = l b := by
    by_cases h : a.1 = b.1
    · exact ⟨X,fun t => ⟨(t,0),rfl⟩,h⟩
    let m := (a.2-b.2)/(a.1-b.1)
    refine ⟨Y-m • X,fun t => ⟨(0,t),?_⟩,?_⟩
    · change t-m*0=t; ring
    change a.2-m*a.1=b.2-m*b.1
    dsimp [m]
    field_simp [sub_ne_zero.mpr h]
    ring
  refine ⟨l,s,?_⟩
  rintro z ⟨u,v,_,_,h,rfl⟩
  rw [map_add,map_smul,map_smul,← e,← add_smul,h,one_smul]


/-- The open cells of the supporting lines suffice up to closure.
Use them both for the interior and for the exterior, which can be
unbounded. -/
theorem chambers (op : IsOpen U) (b : SegmentCover (frontier U)) :
    ∃ C : Set (Set Plane), C.Finite ∧ (∀ V ∈ C, Convex ℝ V ∧ V ⊆ U) ∧
      closure U = ⋃ V : C, closure V.val := by
  obtain ⟨n,a,b,bd⟩ := b
  choose l onto line using fun i => line_coord (a i) (b i)
  let side (i : Fin n) (s : Bool) : Set Plane :=
    if s then {x | l i x < l i (a i)} else {x | l i (a i) < l i x}
  let cell (s : Fin n → Bool) := ⋂ i, side i (s i)
  have cv (s) : Convex ℝ (cell s) := by
    apply convex_iInter
    intro i
    unfold side
    split
    · exact convex_halfSpace_lt (l i).toLinearMap.isLinear _
    exact convex_halfSpace_gt (l i).toLinearMap.isLinear _
  let C := {V ∈ range cell | V ⊆ U}
  have fin : C.Finite := (finite_range cell).subset fun _ h => h.1
  refine ⟨C,fin,?_,?_⟩
  · rintro _ ⟨⟨s,rfl⟩,t⟩
    exact ⟨cv s,t⟩
  let D := ⋂ i, l i ⁻¹' ({l i (a i)} : Set ℝ)ᶜ
  have dense : Dense D := by
    apply dense_iInter_of_isOpen (fun i => isClosed_singleton.isOpen_compl.preimage
      (l i).continuous)
    exact fun i => (dense_compl_singleton _).preimage ((l i).isOpenMap (onto i))
  letI := fin.fintype
  rw [← closure_iUnion_of_finite]
  apply Subset.antisymm _ (closure_mono (iUnion_subset fun v => v.property.2))
  apply closure_minimal _ isClosed_closure
  apply (dense.open_subset_closure_inter op).trans
  apply closure_mono
  rintro z ⟨hz,off⟩
  let s := fun i => decide (l i z < l i (a i))
  have m : z ∈ cell s := by
    apply mem_iInter.mpr
    intro i
    have ne : l i z ≠ l i (a i) := mem_iInter.mp off i
    rcases lt_or_gt_of_ne ne with h | h <;> simp [side,s,h,not_lt_of_gt h]
  have dis : Disjoint (cell s) (frontier Uᶜ) := by
    rw [frontier_compl,Set.disjoint_left]
    intro y hy t
    obtain ⟨i,e⟩ := mem_iUnion.mp (bd t)
    have q := mem_iInter.mp hy i
    cases h : s i <;> simp [side,h,line i _ e] at q
  have sub := (RegularClosedFromSectors.side_dichotomy Uᶜ _ op.isClosed_compl
    (cv s).isPreconnected dis).resolve_left (fun a => interior_subset (a m) hz)
  rw [compl_compl] at sub
  exact mem_iUnion.mpr ⟨⟨_,⟨s,rfl⟩,sub⟩,m⟩

/-- For a regular closed set, mere containment of the frontier in
a finite union of segments implies equality with such a union. -/
theorem SegmentCover.polygonal (b : SegmentCover (frontier A)) (reg : core A = A) :
    PolygonalBoundary A := by
  obtain ⟨I,fi,ci,inside⟩ := chambers isOpen_interior (b.mono frontier_interior_subset)
  have cl : IsClosed A := reg ▸ (show IsClosed (core A) from isClosed_closure)
  obtain ⟨O,fo,co,outside⟩ := chambers cl.isOpen_compl (by rwa [frontier_compl])
  have e : frontier A = (⋃ z : I, closure z.val) ∩ (⋃ z : O, closure z.val) := by
    rw [← inside,← outside,frontier_eq_closure_inter_closure,cl.closure_eq]
    exact congrArg (· ∩ closure Aᶜ) reg.symm
  obtain ⟨n,p,q,h⟩ := b
  letI := fi.fintype
  letI := fo.fintype
  let part (t : Fin n × I × O) :=
    segment ℝ (p t.1) (q t.1) ∩ (closure t.2.1.val ∩ closure t.2.2.val)
  let J := {t : Fin n × I × O // (part t).Nonempty}
  have cut : frontier A = ⋃ j : J, part j := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨i,m⟩ := mem_iUnion.mp (h hz)
      obtain ⟨x,u⟩ := mem_iUnion.mp (e.subset hz).1
      obtain ⟨y,v⟩ := mem_iUnion.mp (e.subset hz).2
      have w : z ∈ part (i,x,y) := ⟨m,u,v⟩
      exact mem_iUnion.mpr ⟨⟨_,z,w⟩,w⟩
    exact iUnion_subset fun j z hz => e.symm.subset
      ⟨mem_iUnion.mpr ⟨j.val.2.1,hz.2.1⟩,mem_iUnion.mpr ⟨j.val.2.2,hz.2.2⟩⟩
  have clip (j : J) : ∃ x y, part j = segment ℝ x y :=
    segment_clip _ _ _ (isClosed_closure.inter isClosed_closure)
      ((ci _ j.val.2.1.property).1.closure.inter
        (co _ j.val.2.2.property).1.closure) j.property
  choose a d eq using clip
  let g := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,a ∘ g,d ∘ g,?_⟩
  rw [cut]
  simp_rw [eq]
  exact (g.surjective.iUnion_comp (fun j => segment ℝ (a j) (d j))).symm

theorem regular_closure (op : IsOpen U) : core (closure U) = closure U :=
  (core_subset isClosed_closure).antisymm
    (closure_mono (interior_maximal subset_closure op))

theorem SegmentCover.polygonal_closure (b : SegmentCover (frontier U)) (op : IsOpen U) :
    PolygonalBoundary (closure U) :=
  (b.mono frontier_closure_subset).polygonal (regular_closure op)

theorem SegmentCover.polygonal_core (b : SegmentCover (frontier A)) :
    PolygonalBoundary (core A) :=
  (b.mono frontier_interior_subset).polygonal_closure isOpen_interior

end
end PolygonDissection.Research.Filling
