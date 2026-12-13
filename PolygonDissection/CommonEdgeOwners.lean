import PolygonDissection.Noncrossing

open Set
namespace PolygonDissection.CommonEdgeOwners
open LocalPolygonGeometry AffineSectorTransport Noncrossing
noncomputable section

/-- The auxiliary exterior has the same boundary and is regular closed. -/
theorem exterior_data {X : Type*} [TopologicalSpace X] (P : Set X)
    (hc : IsClosed P) (hr : closure (interior P) = P) :
    interior ((interior P)ᶜ) = Pᶜ ∧
    closure (interior ((interior P)ᶜ)) = (interior P)ᶜ ∧
    frontier ((interior P)ᶜ) = frontier P := by
  have hi : interior ((interior P)ᶜ) = Pᶜ := by rw [interior_compl,hr]
  refine ⟨hi,?_,?_⟩
  · rw [hi,closure_compl]
  · rw [frontier_compl]
    change closure (interior P) \ interior (interior P) = closure P \ interior P
    rw [hr,interior_interior,hc.closure_eq]

/-- At a common straight-boundary chart, exactly two closed regions contain the
point. Their two labels are derived using unique_interior_owner on each side. -/
theorem exactly_two_at_common_chart {I : Type*} (P : I → Set Plane)
    (hc : ∀ i, IsClosed (P i)) (hreg : ∀ i, closure (interior (P i)) = P i)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (hcover : (⋃ i, P i) = univ) {r : ℝ} (hr : 0 < r)
    (hchart : ∀ i, (0 : Plane) ∈ P i →
      LocalSectors.box r ∩ frontier (P i) = LocalSectors.box r ∩ {z : Plane | z.2=0})
    (habsent : ∀ i, (0 : Plane) ∉ P i → Disjoint (LocalSectors.box r) (P i)) :
    ∃ i j : I, i ≠ j ∧ (∀ k, (0 : Plane) ∈ P k ↔ k=i ∨ k=j) ∧
      upper r ⊆ interior (P i) ∧ lower r ⊆ interior (P j) := by
  have hU : IsOpen (LocalSectors.box r) := isOpen_Ioo.prod isOpen_Ioo
  have h0U : (0 : Plane) ∈ LocalSectors.box r := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hupper : (upper r).Nonempty := by
    refine ⟨(0,r/2),?_⟩
    constructor <;> constructor <;> dsimp <;> linarith
  have hlower : (lower r).Nonempty := by
    refine ⟨(0,-r/2),?_⟩
    constructor <;> constructor <;> dsimp <;> linarith
  have huU : upper r ⊆ LocalSectors.box r := by
    rintro z ⟨hx,hy⟩; exact ⟨hx,by constructor <;> linarith [hy.1,hy.2]⟩
  have hlU : lower r ⊆ LocalSectors.box r := by
    rintro z ⟨hx,hy⟩; exact ⟨hx,by constructor <;> linarith [hy.1,hy.2]⟩
  have hsideAvoid (S : Set Plane) (hSU : S ⊆ LocalSectors.box r)
      (hy : ∀ z ∈ S, z.2 ≠ 0) (i : I) : Disjoint S (frontier (P i)) := by
    apply Set.disjoint_left.mpr
    intro z hz hf
    by_cases hi : (0 : Plane) ∈ P i
    · exact hy z hz (((Set.ext_iff.mp (hchart i hi) z).mp ⟨hSU hz,hf⟩).2)
    · exact Set.disjoint_left.mp (habsent i hi) (hSU hz)
        (by rw [(hc i).frontier_eq] at hf; exact hf.1)
  have huAvoid := hsideAvoid (upper r) huU (fun z hz => ne_of_gt hz.2.1)
  have hlAvoid := hsideAvoid (lower r) hlU (fun z hz => ne_of_lt hz.2.2)
  obtain ⟨i,hi,_⟩ := unique_interior_owner P hc hdis (upper r) hupper
    (((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo 0 r)).isPreconnected)
    (by rw [hcover]; exact subset_univ _) huAvoid
  obtain ⟨j,hj,_⟩ := unique_interior_owner P hc hdis (lower r) hlower
    (((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected)
    (by rw [hcover]; exact subset_univ _) hlAvoid
  have hclu : (0 : Plane) ∈ closure (upper r) := by
    change (0 : Plane) ∈ closure (Ioo (-r) r ×ˢ Ioo 0 r)
    rw [closure_prod_eq,closure_Ioo (show -r ≠ r by linarith),closure_Ioo (ne_of_gt hr).symm]
    constructor <;> constructor <;> dsimp <;> linarith
  have hcll : (0 : Plane) ∈ closure (lower r) := by
    change (0 : Plane) ∈ closure (Ioo (-r) r ×ˢ Ioo (-r) 0)
    rw [closure_prod_eq,closure_Ioo (show -r ≠ r by linarith),closure_Ioo (show -r ≠ 0 by linarith)]
    constructor <;> constructor <;> dsimp <;> linarith
  have hi0 : (0 : Plane) ∈ P i := closure_minimal (hi.trans interior_subset) (hc i) hclu
  have hj0 : (0 : Plane) ∈ P j := closure_minimal (hj.trans interior_subset) (hc j) hcll
  have hne : i ≠ j := by
    intro he
    subst j
    have hsub : LocalSectors.box r ⊆ P i := by
      intro z hz
      rcases lt_trichotomy z.2 0 with hy | hy | hy
      · exact interior_subset (hj ⟨hz.1,hz.2.1,hy⟩)
      · have hf := ((Set.ext_iff.mp (hchart i hi0) z).mpr ⟨hz,hy⟩).2
        rw [(hc i).frontier_eq] at hf
        exact hf.1
      · exact interior_subset (hi ⟨hz.1,hy,hz.2.2⟩)
    have hint := interior_maximal hsub hU h0U
    have hf := ((Set.ext_iff.mp (hchart i hi0) 0).mpr ⟨h0U,rfl⟩).2
    rw [(hc i).frontier_eq] at hf
    exact hf.2 hint
  refine ⟨i,j,hne,?_,hi,hj⟩
  intro k
  constructor
  · intro hk
    have hcl : (0 : Plane) ∈ closure (interior (P k)) := by rw [hreg k]; exact hk
    obtain ⟨z,hzU,hzI⟩ := mem_closure_iff.mp hcl _ hU h0U
    have hzy : z.2 ≠ 0 := by
      intro hzero
      have hf := ((Set.ext_iff.mp (hchart k hk) z).mpr ⟨hzU,hzero⟩).2
      rw [(hc k).frontier_eq] at hf
      exact hf.2 hzI
    rcases lt_or_gt_of_ne hzy with h | h
    · right
      by_contra hkj
      exact Set.disjoint_left.mp (hdis hkj) hzI (hj ⟨hzU.1,hzU.2.1,h⟩)
    · left
      by_contra hki
      exact Set.disjoint_left.mp (hdis hki) hzI (hi ⟨hzU.1,h,hzU.2.2⟩)
  · rintro (rfl | rfl)
    · exact hi0
    · exact hj0

/-- The extra label denotes the exterior of the target, not an extra part. -/
def withExterior {I : Type*} (X : Set Plane) (P : I → Set Plane) : Option I → Set Plane
  | none => (interior X)ᶜ
  | some i => P i

/-- Original simple parts and their simple target give a regular-closed cover
of the entire plane with pairwise disjoint interiors. -/
theorem withExterior_data {I : Type*} (X : Set Plane) (P : I → Set Plane)
    (hX : ProblemStatement.SimplePolygon X) (hP : ∀ i, ProblemStatement.SimplePolygon (P i))
    (hcover : (⋃ i, P i) = X)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    (∀ i, IsClosed (withExterior X P i)) ∧
    (∀ i, closure (interior (withExterior X P i)) = withExterior X P i) ∧
    (⋃ i, withExterior X P i) = univ ∧
    Pairwise (fun i j => Disjoint (interior (withExterior X P i))
      (interior (withExterior X P j))) := by
  have hext := exterior_data X hX.1.isClosed (SimplePolygonLocal.simple_polygon_regular_closed X hX)
  have hsub (i : I) : P i ⊆ X := by
    rw [← hcover]
    exact subset_iUnion P i
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    cases i with
    | none => exact isOpen_interior.isClosed_compl
    | some i => exact (hP i).1.isClosed
  · intro i
    cases i with
    | none => exact hext.2.1
    | some i => exact SimplePolygonLocal.simple_polygon_regular_closed (P i) (hP i)
  · apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ▸ hx)
      exact mem_iUnion.mpr ⟨some i,hi⟩
    · exact mem_iUnion.mpr ⟨none,fun h => hx (interior_subset h)⟩
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j =>
        change Disjoint (interior ((interior X)ᶜ)) (interior (P j))
        rw [hext.1]
        exact Set.disjoint_left.mpr (fun x hx hpi => hx (interior_subset (interior_mono (hsub j) hpi)))
    | some i =>
      cases j with
      | none =>
        change Disjoint (interior (P i)) (interior ((interior X)ᶜ))
        rw [hext.1]
        exact Set.disjoint_left.mpr (fun x hpi hx => hx (interior_subset (interior_mono (hsub i) hpi)))
      | some j => exact hdis (fun h => hij (congrArg some h))

end
end PolygonDissection.CommonEdgeOwners

#print axioms PolygonDissection.CommonEdgeOwners.exterior_data
#print axioms PolygonDissection.CommonEdgeOwners.exactly_two_at_common_chart

#print axioms PolygonDissection.CommonEdgeOwners.withExterior_data
